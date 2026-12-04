# M167 · Snapshot read visibility: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, sequences,
datatypes with destructors (`c[i].val`) and discriminators (`o.Some?`). **New here:** a generic
`Option<T>` and the guard before its destructor (written out, since the spec's `Visible` is ghost),
a backward `while` loop and its bound invariant,
the "scanned suffix fails the test" invariant, an early `return` under an `exists` ensures (and
the witness term it needs), and a pairwise-order precondition that turns "last" into "largest".

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M167` checks that. To try a SKELETON
checkpoint, copy `problem.dfy`, edit the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, at `return true, …` (related location: the `found <==> exists` ensures) | the `exists` has no witness term: the written-out test states the same fact, but `Visible(c, start, i)` is not in the proof | `assert Visible(c, start, i);` before the return (R4) |
| assertion might not hold, at `assert Visible(c, start, i);` (related location: the `<` in `Visible`'s body) | the test lets through a version `Visible` rejects, e.g. `<= start` for `< start` | test exactly what `Visible` says: `c[i].cts.Some? && c[i].cts.v < start` |
| return statement is not allowed in this context (because it is guarded by a specification-only expression) | the `if` tests the ghost `Visible`, so its branch is ghost and cannot return (a resolution error: nothing is verified) | write the test out (R1), then assert `Visible` (R4) |
| a postcondition could not be proved on this return path, at `return true, …` (related location: the `found ==> exists` ensures) | nothing says the versions after `i` are invisible, so `c[i]` may not have the largest timestamp | the scanned-suffix invariant (R3) |
| a postcondition could not be proved on this return path, at `return false, …` | after the loop nothing says the whole chain was scanned and found invisible | the scanned-suffix invariant (R3) |
| this invariant could not be proved to be maintained by the loop, on the scanned-suffix invariant | one pass moved past a version that passed the test | `return` as soon as the test passes (R4) |
| value does not satisfy the subset constraints of 'nat' (in an invariant, at `Visible(c, start, j)`) | `j` is passed to a `nat` parameter and is only known to be `>= i`, and `i` is not known to be `>= 0` | the bound invariant `0 <= i <= \|c\|` (R2, `R2_nat`) |
| destructor 'v' can only be applied to datatype values constructed by 'Some' | `o.v` is read where `o.Some?` is not known: the version may be uncommitted | guard it, `o.Some? && o.v < …` (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `ReadAt`

The domain. Multi-version concurrency control (MVCC, used by PostgreSQL, Oracle and most modern
databases) never overwrites a value in place: each write adds a new version to the key's version
chain, and each version records when its writer committed. A transaction running under snapshot
isolation (SI) reads, for every key, the latest version that committed before the transaction
started: it sees the database as it was at its start time, a consistent snapshot, whatever commits
meanwhile. A version whose writer is still active has no commit timestamp yet (`None`) and is
invisible to everyone. (Its own writer would read it, but that case is out of scope here.) Commits
get increasing timestamps, so the committed versions along a chain have increasing timestamps
(`ChainOK`). In a real chain only the newest version can be uncommitted: a write lock, or
first-updater-wins, stops a second writer while the first is active. `ChainOK` does not demand
that and lets `None` versions sit anywhere. This is a generalization, not a model of real
chains: the read is correct even then, and the proof never needs the restriction.

Statement: `found` says some version of `c` committed before `start`, and then `v` is the value of
the visible version with the largest commit timestamp. Under `ChainOK` that is the visible version
at the largest position, so the read scans from the newest end and stops at the first visible
version. `Visible` and `ChainOK` are ghost predicates, the specification only: code cannot call
`Visible`, so the read writes its test out (R1) and names the witness itself (R4).

### Options and guards

**R1 · the discriminator guard `r.Got? && …`** changes the **goal**: the destructor `r.temp` adds
the goal `r.Got?` (the constructor that has the field), and in `A && B` the verifier checks `B`
knowing `A`. Without the guard the declaration is rejected. A predicate whose body starts with the
guard (`Warm`) gives the same fact wherever it is known to hold: after `if Warm(s, i)` the code may
read `s[i].temp`, and after the `if`, where `s[i]` may be `Missing`, it may not. Placeholders:
`Reading = Missing | Got(temp: int)`, a thermometer log `s: seq<Reading>`, `Warm(s, i)` is
`s[i].Got? && s[i].temp > 20`. In the exercise the type is `Option<nat>`, the constructor `Some`,
the field `v`, and `Visible` is the predicate with the guard; it is ghost, so the read cannot use
it as its test and writes the guard out (`c[i].cts.Some? && c[i].cts.v < start`).

| Experiment | Verifier |
|---|---|
| probe `predicate R1_Unguarded(r: Reading) { r.temp < 0 }` | ✗ "destructor 'temp' can only be applied to datatype values constructed by 'Got'" |
| probe `assert s[i].Got?;` | ✓ known |
| probe `t := s[i].temp;` | ✗ "destructor 'temp' can only be applied to datatype values constructed by 'Got'" |

The first probe is a declaration of its own: uncomment it, see the error, comment it again. The
second sits inside `if Warm(s, i)`, the third after the `if`.

### The backward loop

**R2 · a backward `while i > 0` with `i := i - 1;` first, and `invariant 0 <= i <= |s|`**
changes the **goal list**. In the body, after the decrement, `0 <= i < |s|` is known from the guard
(`i > 0` before it), so `s[i]` is the entry being looked at. After the loop the verifier knows only
the invariants and the negated guard, `i <= 0`: the bound `0 <= i` is what makes that `i == 0`,
when a goal needs `i == 0` (`R2_down`). Dafny infers `i <= |s|` by itself here (`i` only goes down
from `|s|`), but never `0 <= i`. The bound has a second job (`R2_nat`, a loop with no bound): a
formula that passes `j` to a `nat` parameter, as `Warm(s, j)` does, with only `i <= j` known, is
rejected while `i` may be negative. In the exercise that second job is the bound's only job: the
`return false` after the loop needs just `i <= 0`, which the guard gives, but the R3 invariant
calls `Visible(c, start, j)`, whose `j` is a `nat`. Placeholders: `s: seq<Reading>`, the result
`i: int`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant 0 <= i <= \|s\|` | ✗ postcondition `ensures i == 0` |
| probe `assert 0 <= i - 1 < \|s\|;` | ✓ known |
| probe `assert 0 <= i < \|s\|;` | ✓ known |
| probe `assert forall j :: i <= j < \|s\| && Warm(s, j) ==> s[j].Got?;` | ✗ "value does not satisfy the subset constraints of 'nat'" |
| probe `assert forall j :: 0 <= j && i <= j < \|s\| && Warm(s, j) ==> s[j].Got?;` | ✓ known |

The first two probes are in `R2_down`: one sits before the decrement, the other after it, the same
position named before and after `i` moves. The last two are in `R2_nat`, after a loop with no bound
invariant: the claim is rejected until `0 <= j` is stated, so the error is only about the `nat`.

**R3 · `invariant forall j :: i <= j < |s| ==> !Warm(s, j)`** (the scanned suffix fails the
test) changes the **goal list**: every entry already looked at, `s[i..]`, failed. One pass keeps
it: the entry just looked at (the new `i`) failed the `if`, and the rest was covered at the old
`i`, which is `i + 1`. After the loop `i <= 0`, so it covers the whole log, which is what "none
found" means.
Placeholders: `s`, the test `Warm`, the result `any: bool`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall j :: i <= j < \|s\| ==> !Warm(s, j)` | ✗ postcondition `ensures !any ==> forall j :: 0 <= j < \|s\| ==> !Warm(s, j)` |
| probe `assert forall j :: i + 1 <= j < \|s\| ==> !Warm(s, j);` | ✓ known |
| probe `assert forall j :: i <= j < \|s\| ==> !Warm(s, j);` | ✓ known |

The first probe sits right after the decrement (the invariant, at the old `i`), the second after
the `if` (one entry more).

### Stopping at the first match

**R4 · `return e;` inside the loop, under an `exists k :: …` ensures** changes the **goal list**:
it ends the path, so every `ensures` is a goal right there, with what is known at that point (the
invariants at the old `i`, the decrement, the `if` test). The verifier never invents a witness for
an `exists`: it tries only the terms already in the proof that match the quantifier's body, here
`Warm(s, k)`. A test written out (`s[i].Got? && s[i].temp > 20`) states the same fact but is not
that term, so the `exists` fails; `assert Warm(s, i);` names it. A test that calls `Warm(s, i)`
names it too, and then no step is needed (`R4_last`), but only while the predicate is compiled.
Placeholders: `s`, the results `found`, `t`.

| Experiment | Verifier |
|---|---|
| probe `assert exists k :: 0 <= k < \|s\| && Warm(s, k);` | ✗ unknown |
| off R4 `assert Warm(s, i);` | ✗ postcondition `ensures found ==> exists k :: 0 <= k < \|s\| && Warm(s, k)` |
| probe `assert exists k :: 0 <= k < \|s\| && Warm(s, k) && s[k].temp == s[i].temp;` | ✓ known |
| probe `assert forall j :: i < j < \|s\| ==> !Warm(s, j);` | ✓ known |
| probe `assert forall j :: 0 <= j < i ==> !Warm(s, j);` | ✗ unknown |

The first two rows are `R4_any` (the written-out test); the last three sit in `R4_last`, inside
`if Warm(s, i)`. There the witness is known, the entries after `i` are known to fail (R3), and
nothing is known about the entries before `i`: the "last match" ensures needs nothing about them.
In the exercise the first `ensures` (`found <==> exists …`) is the one that needs the witness term
`Visible(c, start, i)`. `Visible` is ghost, so the test is written out as in `R4_any`, and
`assert Visible(c, start, i);` is the step.

### From the last position to the largest timestamp

**R5 · a pairwise-order precondition `requires Rising(s)`** changes the **context**: for any two
positions `a < b` whose entries are both readings, `s[a].temp < s[b].temp`. The verifier uses it,
with no step, at the positions already in the goal: "`i` is the last warm position" becomes "`s[i]`
has the largest warm temperature", since a warm `j` before `i` is smaller and there is none after.
Placeholders: `s`, `Rising(s)`, a position `i`. In the exercise `ChainOK` plays `Rising`, on the
commit timestamps.

| Experiment | Verifier |
|---|---|
| off R5 `requires Rising(s)` | ✗ postcondition `ensures forall j :: 0 <= j < \|s\| && Warm(s, j) ==> s[j].temp <= s[i].temp` |
| probe `assert forall j :: 0 <= j < i && Warm(s, j) ==> s[j].temp < s[i].temp;` | ✓ known |

### Worked combination

**W1 · R3 + R4 + R5, mirrored:** the *coolest* warm reading of a rising log. The scan runs
forward from the oldest end and stops at the first warm entry, so the scanned part is the prefix
`s[..i]` (`invariant forall j :: 0 <= j < i ==> !Warm(s, j)`), the test comes before
`i := i + 1`, and `Rising` makes the first warm entry the coolest (R5). The test calls
`Warm(s, i)`, so the witness needs no step. The mirror of R2's remark holds too: going up from 0,
Dafny infers `0 <= i` but not `i <= |s|`, which `Warm(s, j)` in the prefix invariant needs
(`j < i <= |s|`).

| Experiment | Verifier |
|---|---|
| off W1 `requires Rising(s)` | ✗ postcondition `ensures found ==> exists k :: 0 <= k < \|s\| && Warm(s, k) && s[k].temp == t` |
| off W1 `invariant forall j :: 0 <= j < i ==> !Warm(s, j)` | ✗ postcondition `ensures found ==> exists k :: 0 <= k < \|s\| && Warm(s, k) && s[k].temp == t` |

The exercise is W1 turned around: it wants the *largest* visible timestamp, so it scans from the
newest end (R2), keeps a suffix invariant instead of a prefix one (R3), and stops at the first
visible version from that end (R4). Its test cannot call the ghost `Visible`, so it is written
out with its guard (R1) and followed by `assert Visible(c, start, i);` (R4). It also has a first
`ensures`, "found exactly when some
version is visible". Its `<==` half is the `return false` after the loop, where `i <= 0` and R3
say no version is visible.

## Traps

- **Never read `.v` of an uncommitted version.** `c[i].cts.v < start` without `c[i].cts.Some?`
  first is "destructor 'v' can only be applied to datatype values constructed by 'Some'". Put
  the guard first. `c[i].cts != None` also works as a guard.
- **`Visible` cannot be the test.** It is ghost, so `if Visible(c, start, i) { return … }` is
  "return statement is not allowed in this context (because it is guarded by a
  specification-only expression)", reported before any verification. Write the test out.
- **A written-out test loses the witness.** `if c[i].cts.Some? && c[i].cts.v < start` is the
  same fact as `Visible(c, start, i)`, but the `found <==> exists` ensures fails at
  `return true, …` until `assert Visible(c, start, i);` puts the term in the proof (R4).
- **Strictly before the start.** Visible means a commit time `< start`; a version committed at
  `start` is not in the snapshot. Testing `<= start` makes `assert Visible(c, start, i);` fail
  ("assertion might not hold"); with that assert deleted, both `ensures` fail at `return true, …`.
- **Return at once.** Assigning `found, v := true, c[i].val;` and letting the loop go on fails the
  scanned-suffix invariant ("maintained"): the next pass moves past a visible version and an
  older one may overwrite `v`.
- **The bound invariant `0 <= i` is not optional, though not for the exit.** Dafny infers
  `i <= |c|` for a counter that only goes down, never `0 <= i`. Without it, `Visible(c, start, j)`
  in the R3 invariant fails with "value does not satisfy the subset constraints of 'nat'": `j`
  is a `nat` parameter (`R2_nat`). The exit does not need the bound: `i <= 0` already makes the
  suffix the whole chain. (`var i: nat := |c|;` also gives the bound.)
- **No step for "largest timestamp".** `ChainOK` is a `requires`, so it is in the context the whole
  time, and the verifier instantiates it at `i` and `j` by itself (R5). If the max clause fails,
  the scanned-suffix invariant is missing, not a lemma.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| read a field of one constructor | `o.Some? && o.v < s` (guard first), or a predicate that has the guard | R1 |
| scan from the newest end | `var i := \|s\|; while i > 0 invariant 0 <= i <= \|s\| { i := i - 1; … }` | R2 |
| "the part already scanned fails the test" | `invariant forall j :: i <= j < \|s\| ==> !P(s, j)` | R3 |
| stop at the first match | `if P(s, i) { return true, s[i].x; }` inside the loop | R4 |
| a witness for `exists k :: … P(s, k)` | test with `P(s, i)` itself, or `assert P(s, i);` before the return | R4 |
| "last match" to "largest value" | a pairwise-order `requires` over the positions; no step | R5 |
| a `nat` argument from a counter | the bound `invariant 0 <= i` (Dafny does not infer it going down) | R2 |
| the whole read | W1 turned around: R2's backward loop, R3's suffix invariant, R4's return, the guarded test (R1) and `assert Visible(c, start, i);` (R4) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
