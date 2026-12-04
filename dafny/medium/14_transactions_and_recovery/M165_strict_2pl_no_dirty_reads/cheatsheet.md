# M165 · Strict 2PL prevents dirty reads: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R1's step is in
the predicate `TInv` just above `R1_strengthen`). Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes, `match`, datatype update
`d.(f := v)`, maps and map update `m[k := v]`, `exists`/`forall`, ghost predicates.
**New here:** strengthening a safety property into an inductive invariant, the `forall` statement,
mentioning a term so that a `forall` fact fires (its trigger, defined in R2), and reading a
filtered map comprehension.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M165` checks that. To try a SKELETON
checkpoint, copy `solution.dfy` (or your own `problem.dfy`), edit the copy, and run
`tools/check-file <copy>`. It prints every error, with the clause each one points to.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, related locations `ensures Inv(s')`, a conjunct of `Inv`, then a line inside that conjunct's predicate | after some step, that conjunct of the invariant is not known. In `InvStep` the step is not named: any of the five may be the one | a conjunct that rules out the bad state before the step (R1), or a proof of the conjunct after it (R3) |
| the same, in `InvSafe`, related location `s.dirtyReads == {}` | `Inv` does not give `Safe` | `Safe(s)` as a conjunct (R1) |
| the same, in `InitInv` | a conjunct is false in the initial state | drop or fix that conjunct |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for the arbitrary `u, w, j` | mention the terms the old facts need (R2), or a conjunct that gives the missing fact (R1) |
| element might not be in domain | a map lookup `m[k]` where `k in m` is not known (in `Inv`: `s.dirty[k]`) | guard it: `k in m ==> … m[k] …` |

---

## Part 1 · `Inv`

The domain. A transaction that reads a value another transaction wrote and has not committed yet
has made a **dirty read**: if the writer later aborts or writes again, the reader acted on a value
that never existed in any committed state. **Two-phase locking (2PL)** says a transaction acquires
locks, then releases them, never acquiring after a release. **Strict** 2PL keeps every lock until
the transaction ends (here: until `Commit`). Readers take `S` (shared) locks, writers `X`
(exclusive), and `X` excludes every other holder. A writer takes `X` on `k` before its write and
keeps it until it commits, so the lock lasts at least as long as the write is uncommitted, and
nobody else can hold a lock on `k`, let alone read it, in that time. This exercise proves that
argument on a state machine: `dirtyReads` records every dirty read, and `Safe` says it stays
empty. The machine does not model the two-phase rule itself (after `Commit(t)`, `t` may lock
again): the proof uses only "X is held until `Commit`" and "X excludes every other holder".

Statement: write the body of `Inv`, a property of states such that `Init ==> Inv` (`InitInv`),
`Inv ==> Safe` (`InvSafe`) and `Inv` before any step gives `Inv` after it (`InvStep`, Part 2). The
two frozen lemmas have empty bodies, so they must follow from your `Inv` with no proof.

**R1 · a conjunct added to an invariant** changes the **context** of every step lemma: it is
known before the step (`requires Inv(s)`), and it is one more **goal** after the step
(`ensures Inv(s')`). A safety property that is true in every reachable state can still fail to be
**inductive**: some unreachable state satisfies it, and one step from there breaks it. Then
`Inv := Safe` fails the step lemma, and the fix is a conjunct that rules those states out, which
every step must keep too. The verifier reports the conjunct that fails after the step, never the
one that is missing before it: read the failing step as "which state did it start from?".
Placeholders: the tank `Tank(level, reserve, alarms)`, the steps `Pour` and `Refill(d)`, the
safety property `TSafe` (no alarm). A Pour from level 0 with reserve -1 records an alarm, so both
conjuncts are needed.

| Experiment | Verifier |
|---|---|
| off R1 `&& p.level >= 0` | ✗ postcondition `ensures TInv(p')` |
| off R1 `&& p.reserve >= 0` | ✗ postcondition `ensures TInv(p')` |
| probe `assert p.level + p.reserve >= 0;` | ✓ known |

The probe is the reason a Pour records nothing: the two conjuncts give it. In the exercise, ask the
same about a `Read`: which fact about the state before it makes `k in s.dirty && s.dirty[k] != t`
false while `t` holds a lock on `k`? Two facts together: the dirtying transaction still holds `X` on
`k` (strict 2PL), and `X` excludes every other holder (`Valid`). Each is a conjunct.

## Part 2 · `InvStep`

Statement: every step keeps `Inv`. With the three conjuncts, the verifier proves `Safe` and the
dirty-keys conjunct after every step, and `Valid` after `Read` and `Write`, with no help: it
unfolds `Next`, the five `NextStep` cases and the map comprehensions of `Commit` and `ReleaseAll`
by itself (R4). What remains is `Valid(s'.lt)` after `LockS`, `LockX` and `Commit`, and one
`forall` statement (R3) whose body mentions the right terms (R2) covers all of them.

**R2 · mentioning a term** (`var x, y := Holder(m, i), Holder(m, j);`) changes the **context**.
A `forall` fact has a **trigger**: a term pattern that Dafny picks from the fact's body (for
`OneDesk(m)`, the analogue of `Valid(s.lt)`, it is `Holder(m, _)`, the old map). The verifier uses
the fact only at terms already in the proof that match the trigger. A goal about the new map
mentions only `Holder(Leave(m, b), _)`, so the old fact is never used, although it is exactly what
the proof needs. Writing the old map's terms at the same arguments puts them in, and the fact
fires. The verifier already knows the arguments are related (the probe: the old desk is held); it
is only the quantified fact that sleeps. Placeholders: desks `m: map<nat, nat>` (desk -> badge),
`Holder(m, j)` (`Taken(m[j])` if desk `j` is taken, `Free` if not), `OneDesk(m)` (no badge holds
two desks), `Leave(m, b)` (badge `b` gives all its desks back).

| Experiment | Verifier |
|---|---|
| probe `assert Holder(m, i).Taken?;` | ✓ known |
| off R2 `var x, y := Holder(m, i), Holder(m, j);` | ✗ postcondition `ensures Holder(Leave(m, b), j) != Holder(Leave(m, b), i)` |

**R3 · a `forall` statement** changes the **goal**: to prove a `forall` goal
`forall i, j :: P(i, j) ==> Q(i, j)` (here `OneDesk(Leave(m, b))` unfolded), prove the body for an
arbitrary pair with `P(i, j)` known; after the statement the whole `forall` is known. Two forms:

- `forall i: nat, j: nat | P(i, j) ensures Q(i, j) { … }`: the body proves `Q(i, j)`. This is the
  form the exercise uses (W1), and the body is the only place per-pair help can go, since `i` and
  `j` are bound only there. Without enough help: "possible violation of postcondition of forall
  statement" at its `ensures`.
- `forall i: nat, j: nat | P(i, j) { L(i, j); }`: when the body is one lemma call, `ensures` may be
  left out, and the conclusion is `L`'s `ensures` at every pair. The guide's step is this form,
  with R2's per-pair lemma as `L`: it lifts R2 to every pair.

Without the statement there is no pair to name, and the lemma's `forall` goal fails. To write the
statement, read the predicate you are proving as `forall i, j :: P(i, j) ==> Q(i, j)`: the left
side of `==>`, `P`, becomes the range (after `|`), and the right side, `Q`, the `ensures`, with the
new state in place of the old.
Placeholders: as in R2.

| Experiment | Verifier |
|---|---|
| probe `assert OneDesk(Leave(m, b));` | ✗ unknown |
| off R3 `forall i: nat, j: nat \| i != j && Holder(Leave(m, b), i).Taken? { R2_mention(m, b, i, j); }` | ✗ postcondition `ensures OneDesk(Leave(m, b))` |

The probe sits before the statement: the goal is not known yet. In the exercise the bound names are
`u, w` and the key, and the predicate is `Valid`; name the key `j`, since `k` is not free in the
lemma but reads as the step's key.

**R4 · a filtered map comprehension** `map j | j in m && m[j] != b :: m[j]` changes the
**context** with no step: a key is in the result exactly when it is in `m` and passes the filter,
and its value there is `m`'s. So `Leave(m, b)`, and the exercise's `ReleaseAll` and the new
`dirty` map of `Commit`, are read by the verifier at any key by itself. Placeholders: `m`, `b`, a
key `j in m`.

| Experiment | Verifier |
|---|---|
| probe `assert m[j] != b ==> j in Leave(m, b) && Leave(m, b)[j] == m[j];` | ✓ known |
| probe `assert m[j] == b ==> j !in Leave(m, b);` | ✓ known |
| probe `assert Holder(Leave(m, b), j) == (if m[j] == b then Free else Taken(m[j]));` | ✓ known |

### Worked combination

**W1 · R3 + R2 on a machine step:** a badge `c` takes a free desk `k` (only when it holds none), or
gives all its desks back. `OneDesk` is kept by either step. There is no case split and no `:|` on
the step: the `requires` has `exists a: DAct :: DNext(m, m', a)`, and the verifier unfolds the
`match` itself, so one `forall` statement whose body mentions the old map at the same pair covers
both steps.

| Experiment | Verifier |
|---|---|
| off W1 `var x, y := Holder(m, i), Holder(m, j);` | ✗ forall postcondition `ensures Holder(m', j) != Holder(m', i)` |

The exercise's `InvStep` is W1 with `Valid` for `OneDesk`, `HeldMode(_, _, j)` for `Holder(_, j)`
at two transactions instead of two desks, and five steps instead of two.

## Traps

- **`Safe` is the conclusion, not the invariant.** `Inv := Safe(s)` makes `InitInv` and `InvSafe`
  verify and `InvStep` fail at the `Safe` conjunct: a `Read` from a state where `k` is dirty by
  another transaction records a dirty read. Such a state is unreachable, and only an invariant
  conjunct can say so (R1).
- **Both lock facts are needed.** "Every dirty key is held in X by its writer" without `Valid`
  says nothing about the reader. `Valid` without it says nothing about `dirty`. Without the dirty
  conjunct `InvStep` fails at `Safe`; without `Valid` the `forall` statement for `Valid(s'.lt)`
  fails (and, being assumed after it fails, hides the `Read` case).
- **The error names the conjunct after the step, not the one missing before it.** When `InvStep`
  fails at `Safe`, the fix is not a proof of `Safe`; it is a new conjunct.
- **Guard the map lookup in `Inv`.** `forall k :: HeldMode(s.lt, s.dirty[k], k) == Some(X)` gives
  "element might not be in domain"; write `k in s.dirty ==> …`.
- **`Valid(s'.lt)` needs the old terms mentioned** (R2). A `forall` statement with an empty body,
  or mentioning only one of `HeldMode(s.lt, u, j)` and `HeldMode(s.lt, w, j)`, fails: `Valid(s.lt)`
  is about two transactions at once, and its trigger needs both terms.
- **No case split is needed.** Naming the step (`var st :| NextStep(s, s', st); match st …`) is
  allowed and verifies, but adds nothing: the verifier splits `NextStep`'s `match` itself.
- **`InitInv` and `InvSafe` are frozen with empty bodies.** A conjunct that needs a proof at
  `Init` (or does not give `Safe`) cannot be rescued there: change the conjunct.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an invariant stronger than the safety property | `ghost predicate Inv(s) { && Safe(s) && … }`, one conjunct per line | R1 |
| which conjunct to add | the state before the failing step that breaks the conjunct: rule it out | R1 |
| a conjunct about a map's entries | `&& (forall k :: k in m ==> P(k, m[k]))` | R1 |
| prove a `forall` goal pair by pair | `forall u, w \| P(u, w) ensures Q(u, w) { … }` | R3 |
| make an old `forall` fact fire | `var a, b := F(old, u), F(old, w);` in the body, same arguments as the goal | R2 |
| read a filtered map comprehension | nothing: `map j \| j in m && m[j] != b :: m[j]` is known at every key | R4 |
| a step lemma with no case split | `requires Inv(s) && Next(s, s')`, one `forall` statement for the hard conjunct | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
