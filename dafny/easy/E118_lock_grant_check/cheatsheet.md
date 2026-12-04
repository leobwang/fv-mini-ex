# E118 · Lock grant check: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with `requires`/`ensures`, `if` statements, sequences `s[i]` and
`|s|`, datatypes, `forall`/`exists` in specifications, loops with a prefix invariant and an early
`return` (E008). **New here:** pairs `(a, b)` and their components `.0`/`.1`, a `for` loop over a
sequence whose prefix invariant has a filter, an early `return` whose invariant and test make the
current entry the *first* witness of an `exists` postcondition, a bool result specified with
`<==>`, and the lock model that the locking problems of this topic share: transactions are `nat`,
lock modes are `S` and `X`, and only `S` with `S` is compatible.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the error it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E118` checks that. To try a SKELETON
checkpoint, copy `problem.dfy` with your body in it and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what is known at that `return` (or at the end) does not give that `ensures` | the invariant that carries the missing fact out of the loop (R2), or the right values in that `return` |
| this invariant could not be proved to be maintained by the loop | the body does not keep the invariant from `i` to `i + 1` | leave the loop at an entry that breaks it (R3), or fix the test in front of the `return` |
| index out of range | `s[i]` with `i` not known to be in `0 .. \|s\| - 1` | a guard `\|s\| > 0`, a `requires`, or the loop bound (R1) |
| out-parameter 'ok', which is subject to definite-assignment rules, might be uninitialized at this return point | a path ends without giving `ok` a value | every path ends in `return false, …;` or `return true, …;` |
| assertion might not hold | the asserted fact is not known there (or is false) | the step that would supply it |

---

## Part 1 · `CanGrant`

Statement: a database **lock manager** decides whether a transaction may lock a key. Under
two-phase locking a transaction locks a key in **shared** mode `S` to read it and in
**exclusive** mode `X` to write it, and many readers may share a key but a writer must be alone.
For one key, `holders: seq<(nat, Mode)>` lists the locks already granted: the entry `(u, md)`
means transaction `u` holds the key in mode `md`. The frozen `Compatible(held, req)` says a lock
held in mode `held` lets another transaction get mode `req`; it is true only for `(S, S)`.
`CanGrant(holders, t, m)` answers transaction `t`'s request for mode `m`:

- `ok` is true exactly when every entry of **another** transaction is compatible with `m`. The
  entries of `t` itself are ignored. A transaction never waits for itself: asking for a lock it
  already holds is granted, and an **upgrade** (`t` holds `S` and asks for `X`) is granted exactly
  when `t` is the only holder.
- When `ok` is false, `blocker` is the transaction of the **first** entry (in list order) that
  conflicts: the transaction `t` would wait for. "First" is in the `ensures` as "every earlier entry
  of another transaction is compatible", so `blocker` is a single, fixed answer.
- When `ok` is true, `blocker` is not constrained (return `0`).

Later locking problems of this topic declare `Mode` and `Compatible` again, byte for byte.

### Pairs

**R1 · a pair `(a, b)` of type `(A, B)`** changes the **context**: `(a, b).0 == a` and
`(a, b).1 == b` are known with no step. A pair type is built in, so no datatype is needed. In a
sequence of pairs, `r[i].1` is the second component of entry `i`, and the index `r[i]` adds the
goal `0 <= i < |r|`. Placeholders: the guide's readings `r: seq<(nat, int)>`, pairs
(sensor, value), in the lemma `R1_pairs(r)`.

| Experiment | Verifier |
|---|---|
| probe `assert (7, -2).0 == 7 && (7, -2).1 == -2;` | ✓ known |
| probe `var v := r[0].1;` | ✗ index `var v := r[0].1;` |
| probe `var v := if \|r\| > 0 then r[0].1 else 0;` | ✓ known |

### Scanning the holders

**R2 · `invariant forall j :: 0 <= j < i && Q(s[j]) ==> P(s[j])`** (a prefix invariant with a
filter) changes the **goal list**: "every entry scanned so far that `Q` selects passes". It holds at
`i = 0` (nothing scanned), one pass keeps it when entry `i` passes or is not selected, and after
the loop, at `i = |s|`, it is the fact about the whole sequence. Without it the verifier forgets
what the loop checked. Entries the filter skips may be anything. The filter goes in the range,
before `==>`. Placeholders: `s: seq<int>`, the skipped value `skip`, `P` is "positive", in
`R2_PositiveExcept(s, skip)`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall j :: 0 <= j < i && s[j] != skip ==> s[j] > 0` | ✗ postcondition `ensures ok ==> forall j :: 0 <= j < \|s\| && s[j] != skip ==> s[j] > 0` |
| probe `assert forall j :: 0 <= j < i ==> s[j] > 0;` | ✗ unknown |

The probe drops the filter, and fails: an entry equal to `skip` was never checked. In
`CanGrant` the filter is "another transaction's entry", `holders[j].0 != t`.

### Leaving at the first conflict

**R3 · `return` inside a loop** (an early exit) changes the **goal list**: the method ends there,
so every `ensures` is a goal at that point, with the invariant (about `j < i`) and the test (about
`i`) known. The invariant need not hold for `i + 1`. Together they say "`i` is the **first**
failing entry", and the term `s[i]` in the test is the witness that an `exists` goal needs (the
verifier never invents a witness; it tries the terms it has seen). Without the exit the loop goes
on, and the prefix invariant is not kept past the failing entry. Placeholders: `s: seq<int>`,
`R3_HasNegative(s)`, whose result `found` says some entry is negative.

| Experiment | Verifier |
|---|---|
| probe `assert forall j :: 0 <= j < i ==> s[j] >= 0;` | ✓ known |
| probe `assert exists j :: 0 <= j < \|s\| && s[j] < 0;` | ✓ known |
| probe `assert forall j :: 0 <= j < i + 1 ==> s[j] >= 0;` | ✗ unknown |
| off R3 `return true;` | ✗ invariant maintained `invariant forall j :: 0 <= j < i ==> s[j] >= 0` |

The first two probes are the two halves of the first `ensures` at the `return`: the prefix before
`i` passes, and `i` is a witness. The third is what the loop would need to go on, and is false.

### Worked combination

**W1 · R1 + R2 + R3:** is every reading at most `limit`, and if not, which sensor sent the first
reading over it? `ok` is specified with `<==>`, so each `return` proves one side: `return true, …`
after the loop proves the `forall` from the invariant at `i = |r|` (R2), and `return false, …` in
the loop proves its negation from the witness `r[i]` (R3). `who` is the sensor `r[i].0` of that
entry (R1). Placeholders: `r: seq<(nat, int)>`, `limit: int`, `W1_FirstHot(r, limit)`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall k :: 0 <= k < i ==> r[k].1 <= limit` | ✗ postcondition `ensures !ok ==> (exists j :: 0 <= j < \|r\| && r[j].0 == who && r[j].1 > limit &&` · ✗ postcondition `ensures ok <==> (forall j :: 0 <= j < \|r\| ==> r[j].1 <= limit)` |
| off W1 `return false, r[i].0;` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> r[k].1 <= limit` |
| probe `assert forall j :: 0 <= j < \|r\| ==> r[j].1 <= limit;` | ✓ known |

Without the invariant both returns fail: the early one loses "every earlier reading is in range"
(the *first* part of the second `ensures`), and the final one loses the `forall`. `CanGrant` is W1
with R2's filter (skip `t`'s own entries) and `!Compatible(…, m)` in place of "over the limit".

## Traps

- **A transaction never waits for itself.** Testing only `!Compatible(holders[i].1, m)` makes `t`
  block on its own `S` lock when it asks to upgrade, and return itself as `blocker`: two "a
  postcondition could not be proved on this return path" errors at the early return, one for each
  `ensures`. The test is `holders[i].0 != t && !Compatible(holders[i].1, m)`.
- **"First" rules out the shortcut.** `ok := forall i :: …;` (a compiled quantifier over the
  indices) followed by `var i :| 0 <= i < |holders| && holders[i].0 != t && !Compatible(…);` gives
  *some* conflicting entry, not the first: "a postcondition could not be proved on this return
  path" for the `!ok` ensures. Adding the "every earlier entry" condition to the `:|` gives
  "cannot establish the existence of LHS values that satisfy the such-that predicate": proving a
  least index exists needs exactly the loop.
- **Return at the conflict.** Setting `ok, blocker := false, holders[i].0;` and letting the loop
  go on gives "this invariant could not be proved to be maintained by the loop": the scanned
  prefix now contains a conflict.
- **`X` conflicts with everything, including `X`.** `Compatible` is true only for `(S, S)`. A
  request for `X` is granted only when no other transaction holds the key at all.
- **The filter goes before `==>`.** `forall j :: 0 <= j < i && holders[j].0 != t ==> …` selects
  the entries the claim is about. Moving the filter after `==>` (`… ==> holders[j].0 != t && …`)
  claims every scanned entry belongs to another transaction, which `t`'s own entry breaks: "this
  invariant could not be proved to be maintained by the loop".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a pair and its parts | `(u, md)`, `p.0`, `p.1`; type `(nat, Mode)` | R1 |
| a component of entry i | `holders[i].0`, only where `0 <= i < \|holders\|` is known | R1 |
| a loop over a sequence | `for i := 0 to \|s\| invariant … { … }` | R2 |
| "every relevant entry so far passes" | `invariant forall j :: 0 <= j < i && Q(j) ==> P(j)` | R2 |
| stop at the first failing entry | `if Q(i) && !P(i) { return false, … ; }` | R3 |
| a witness for `exists j :: … s[j] …` | have `s[i]` in the test in front of the `return` | R3 |
| a bool result with `ok <==> F` | `return true` where `F` is known, `return false` where a counterexample is | W1 |
| lock modes | `datatype Mode = S \| X`; only `(S, S)` compatible | Part 1 |
| ignore the requester's own locks | `holders[i].0 != t` in the test and the invariant | Part 1 |
| try a checkpoint | `tools/check-file <copy of problem.dfy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
