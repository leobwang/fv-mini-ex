# H114 · Escrow refunds under re-entrant interleavings: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R1 is the
predicate `BikeInv` and the lemma after it). Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes, `match`, datatype update
`d.(f := v)`, sequence update `s[i := v]`, `exists`; a fold over an event stream proved by a
recursive lemma call at the next state (M185); a head-first `Sum` and its update lemma
`SumUpdate` (M192, given here); a counterexample to induction (E108). **New here:** designing the
inductive invariant of an interleaving model yourself; a step lemma as a `match` with one guarded
lemma call per changed sum; a pointwise identity between sums by induction on four tails; the sum
of a sequence comprehension; generalizing a fold induction over its start state; splitting a fold
over a concatenation with two extensionality asserts; a bound read off an update lemma's `nat` side; a stepping-stone assert for a fold on a symbolic start state; and an
existential witness that is one asserted fact about a literal schedule.

**Re-entrancy in one paragraph.** A contract that pays someone makes an external call, and the
payee's code runs during that call. It may call the contract again before the first call has
returned. If the contract pays first and updates its books afterwards (interaction before effect),
the second call still sees the old books and pays again: the 2016 DAO hack. The standard defence
is checks-effects-interactions (CEI): check the request, update your own books, and only then call
out. The exercise models one refund as two steps, `Begin(k)` and `Finish(k)`, with the re-entry
point between them, and lets an adversary interleave any steps of any bidders. "Exactly once" is
two facts: at most once (`EscrowCorrect`: every schedule ends `Safe`, however the steps interleave,
so nobody is paid past the deposit) and the refund completes (`Refund`: whatever schedule the
adversary ran before `k`'s refund began, `k`'s own `Begin(k)` then `Finish(k)` leaves `k` paid in
full, so what ran before can neither block nor shrink it). `Refund` is a fact about one concrete
two-step extension of the run, not an "eventually" property.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the conjunct of a predicate that failed. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H114` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, in `StepInv` (+ related location "this proposition could not be proved" at one conjunct of `Inv`) | some step, from a state your `Inv` allows, breaks that conjunct. The state may be one no schedule reaches: a counterexample to induction | find the step and the bad old state; add a conjunct that rules it out (R1). If the conjunct is the books, a `SumUpdate` call may be missing instead (R2) |
| the same error in `EscrowCorrect` (+ related location at a clause of `Safe`) | `Inv` at the final state does not give that clause, or `Sum3` was not called | the conjunct or the call that gives it (W1) |
| a precondition for this call could not be proved (+ related location at a conjunct of `Inv`) | a lemma that requires `Inv` is called where `Inv` is not known, such as the recursive call of `RunInv` before `StepInv`, or `StepInv` in `Refund` before `RunInv` | call the lemma that gives it first (R5) |
| a precondition for this call could not be proved, at a `SumUpdate` call (related location `requires i < \|s\|`) | the call is outside the branch where the index is known in range, or (in `Refund`) `Inv` has no lengths | move it inside the `if Has(s, p) && …` branch (R2); keep the lengths in `Inv` (R1) |
| index out of range, inside `Inv` | an index `s.owed[k]` with `k < \|init\|` but no length conjunct | keep the lengths as the first conjunct |
| Verification out of resource | the verifier gave up: here, an automatic induction that wanders (`Sum3` without `{:induction false}`) | keep `{:induction false}` and write the call (R3) |
| a postcondition could not be proved, in `RunAppend`, at the `if \|a\| == 0` or the `else` line | `a + b` is not known to be `b` (empty case), or `(a + b)[1..]` is not known to be `a[1..] + b`, or the call is missing | the two extensionality asserts and the call (R6) |
| a postcondition could not be proved, in `Refund` (related location its `ensures`) | the run was not split, `Inv` is not known after `Begin(k)`, `Finish(k)`'s check `flight[k] <= bal` is not known to pass, or `Run` did not unfold through both steps | `RunAppend` (R6), `StepInv` (R5), the bound call (R7) and the stepping stone (R8) |
| assertion might not hold, on a literal schedule | the fold of that schedule does not give the asserted value: the schedule is not an attack | compute the run by hand, step by step (R9) |
| five errors, and more after fixing them | Dafny lists at most five errors per lemma | fix those, re-run, read the next ones |

---

## Part 1 · `Inv`

Statement: the state is `Vault(owed, flight, recv, bal)`. `owed[k]` is what bidder `k` is still
owed, `flight[k]` the amount of `k`'s payment in flight (after `Begin(k)`, before `Finish(k)`),
`recv[k]` what `k` has received, `bal` the contract's money; `init[k]` is `k`'s deposit. `Exec` is
the CEI contract: `Begin(k)` sets `owed[k]` to 0 and writes the amount into `flight[k]`;
`Finish(k)` moves `flight[k]` from `bal` to `recv[k]`. `Safe` holds after every schedule but is
not inductive, so `Inv` is `Safe`'s facts plus the facts that make them inductive. Its body is
`true` in the stub.

**R1 · a strengthening conjunct** changes the **context** and the **goal** of the step lemma. The
lemma may assume the conjunct of the old state (context), and must prove it again of the new state
(goal). A property that holds on every run can still fail the step lemma: from a state the
invariant allows but no run reaches, one step breaks it. That state is a counterexample to
induction, and the error's related location names the conjunct that broke. The fix is a fact about
the old state that rules the bad state out, written as a new conjunct; it must itself be kept by
every step. Placeholders: the guide's bike station `Bikes(docked, riding, total)` with steps `Rent`
and `Back`; the wanted property is `docked <= total`.

| Experiment | Verifier |
|---|---|
| off R1 `&& b.docked + b.riding == b.total` | ✗ postcondition `b.docked <= b.total` |
| probe `assert BikeStep(Bikes(3, 1, 3), Back) == Bikes(4, 0, 3);` | ✓ known |
| probe `assert BikeInv(Bikes(3, 1, 3));` | ✗ unknown |

The first probe is the counterexample to induction: from `Bikes(3, 1, 3)` (3 docked of 3, so
"docked ≤ total" holds) `Back` docks a fourth bike. The second shows that the strengthened
invariant excludes that state. In the exercise the same loop finds the roles listed in the `Inv`
SKELETON. The lengths alone pass `StepInv` (no step changes a length; only `EscrowCorrect` and
`Refund` fail), so start the loop with a sum fact as well: a first guess with the lengths and the
books balance fails `StepInv` in the `Begin` branch, related location the books. The bad old state
has `owed[k] = 3` and `flight[k] = 2`: `Begin(k)` *overwrites* `flight[k]` with 3, and 2 units
vanish from the sums while `bal` keeps them. No schedule reaches that state: ask which steps make
`owed[k]` and `flight[k]` nonzero, and whether one run can have both at once. The fact that rules
the state out is role 3, the one role the SKELETON leaves to you; adding role 2 alone does not
remove this error (its related location moves to role 2). Role 2, the per-bidder conservation law,
is what `EscrowCorrect`'s `Sum3` call and `Safe`'s per-bidder clauses need.

## Part 2 · `StepInv`

Statement: from `Inv(init, s)`, one step `Exec(s, o)` keeps `Inv`, for every `o`, including a
`Begin(k)` that re-enters while `k`'s payment is in flight (its check refuses it: `owed[k]` is
already 0).

**R2 · `match a` with a lemma call in each guarded branch** changes the **goal list**: one goal per
constructor, and in each case the step function unfolds to that case's `if`. Where the step's
check fails the state is unchanged and nothing is needed. Where it passes, the sum of the updated
sequence needs the update lemma (the guide's `TallyAt`, the exercise's `SumUpdate`), once per
summed sequence the step changes. That lemma requires the index in range, which holds only inside
the branch: the probe calls it outside. Placeholders: the guide's cloakroom `Cloak(hooks, desk)`
with `Hang(h)` and `Fetch(h)`, and `CloakOK(total, c)`: `desk + Tally(hooks) == total`.

| Experiment | Verifier |
|---|---|
| probe `TallyAt(c.hooks, h, 0);` | ✗ precondition `requires j < \|t\|` |
| off R2 `TallyAt(c.hooks, h, c.hooks[h] + 1);` | ✗ postcondition `c.desk + Tally(c.hooks) == total` |
| off R2 `TallyAt(c.hooks, h, c.hooks[h] - 1);` | ✗ postcondition `c.desk + Tally(c.hooks) == total` |

In the exercise, `Begin` changes two summed sequences (`owed` and `flight`), so it needs two
`SumUpdate` calls; `Finish` changes one (`flight`; `recv` is in no `Sum` of `Inv`). Each call is
made on the OLD sequence (`s.owed`, `s.flight`), with the new value: its `ensures` is about
`s.owed[p := 0]`, which is exactly what `Exec(s, o).owed` unfolds to.

## Part 3 · `Sum3`

Statement: four sequences of equal length with `a[k] + b[k] + c[k] == d[k]` at every index have
`Sum(a) + Sum(b) + Sum(c) == Sum(d)`. `EscrowCorrect` uses it to turn role 2 into `Safe`'s
conservation clause.

**R3 · a recursive call on the tails** changes the **context**: a fact about sequences entry by
entry becomes a fact about their sums. `Tally(a)` unfolds to `a[0] + Tally(a[1..])` by itself (the
probe), and the call gives the same fact for the tails `a[1..]` and `b[1..]`. Its entry-by-entry
`requires` holds for the tails with no step: `a[1..][k]` is `a[k + 1]`. With
`{:induction false}` the call is the only induction. Placeholders: `a b: seq<nat>` of equal
length with `a[k] <= b[k]` everywhere.

| Experiment | Verifier |
|---|---|
| probe `assert Tally(a) == a[0] + Tally(a[1..]);` | ✓ known |
| off R3 `R3_tails(a[1..], b[1..]);` | ✗ postcondition `ensures Tally(a) <= Tally(b)` |

`Sum3` is the same with four tails in one call.

## Part 4 · `SumZeros`

Statement: `Sum(seq(n, _ => 0)) == 0`. `Init`'s `flight` is such a comprehension, and
`Sum(flight)` is in `Inv`'s books, so `Inv` at `Init` needs it (`Init`'s `recv` is a comprehension
too, but no `Sum` of `Inv` reads it).

**R4 · `assert seq(n, _ => 1)[1..] == seq(n - 1, _ => 1);`** changes the **context**. The sum of
a comprehension unfolds to its head plus the sum of its *tail*, a slice of the comprehension. The
verifier knows each element (the probe) but does not see by itself that the tail is the
comprehension of length `n - 1`. The assert compares the two element by element
(extensionality); then the recursive call at `n - 1` is about the same sequence. Both lines are
needed. Placeholders: `Tally` of `n` ones, which is `n`.

| Experiment | Verifier |
|---|---|
| probe `assert seq(n, _ => 1)[0] == 1;` | ✓ known |
| off R4 `assert seq(n, _ => 1)[1..] == seq(n - 1, _ => 1);` | ✗ postcondition `ensures Tally(seq(n, _ => 1)) == n` |
| off R4 `R4_ones(n - 1);` | ✗ postcondition `ensures Tally(seq(n, _ => 1)) == n` |

## Part 5 · `RunInv`

Statement: `Inv` at any start state `s` gives `Inv` after any schedule from `s`.

**R5 · an induction over a head-first fold, generalized over the start state** changes the
**context**. `Coats(c, cs)` (the exercise's `Run(s, sched)`) is `Coats(CoatStep(c, cs[0]),
cs[1..])`: the rest of the list runs from the *next* state. So the lemma is stated for every
start state with the invariant, the step lemma gives the invariant at the next state, and the
recursive call there is the induction hypothesis. A lemma fixed at one start state (like
`EscrowCorrect`, at `Init(init)`) cannot be proved this way: its hypothesis would be about the wrong
state. Placeholders: `CloakOK(total, c)` and the step lemma `R2_step`.

| Experiment | Verifier |
|---|---|
| off R5 `R2_step(total, c, cs[0]);` | ✗ precondition `requires CloakOK(total, c)` |
| off R5 `R5_run(total, CoatStep(c, cs[0]), cs[1..]);` | ✗ postcondition `ensures CloakOK(total, Coats(c, cs))` |

Without the step lemma, the recursive call's `requires` is unknown at the next state; without
the call, nothing is known after the step at all. The milestone carries `{:induction false}`:
without it, Dafny's automatic induction supplies the hypothesis by itself and the recursive call
in `RunInv` is not needed.

## Part 6 · `EscrowCorrect`

Statement: every schedule from `Init(init)` ends `Safe`.

**W1 · R4 + R5:** from a start state built by a comprehension to a fact after any list of steps.
The guide's `Opening(n)` hangs one coat on each of `n` hooks, with two at the desk. The start
state's invariant needs the sum of the comprehension (R4's lemma; the probe shows it is not known
without it). Then the fold lemma (R5) carries the invariant to the end, where the wanted fact
follows with no step.

| Experiment | Verifier |
|---|---|
| probe `assert CloakOK(n + 2, Opening(n));` | ✗ unknown |
| off W1 `R4_ones(n);` | ✗ precondition `requires CloakOK(total, c)` |
| off W1 `R5_run(n + 2, Opening(n), cs);` | ✗ postcondition `ensures Coats(Opening(n), cs).desk <= n + 2` |

`EscrowCorrect` follows W1, with one more step at the end: `Safe`'s conservation clause is a fact
about sums, and the final state's `Inv` states it entry by entry (role 2), so the pointwise-sum
milestone of Part 3 is the bridge.

## Part 7 · `RunAppend`

Statement: `Run(s, a + b) == Run(Run(s, a), b)`: running a concatenation is running `b` from
where `a` ends. `Refund` uses it to split the adversary's schedule `sched` from `k`'s own two
steps.

**R6 · two extensionality asserts in an induction over a concatenation** change the
**context**. A head-first function on `a + b` unfolds to the head `(a + b)[0]`, which the verifier
knows is `a[0]` (the probe), and to the tail `(a + b)[1..]`, which it does not know is
`a[1..] + b`. The assert `(a + b)[1..] == a[1..] + b` compares the two element by element; then the
recursive call at `a[1..]` is about the same sequence. The empty case needs its own assert: for an
empty `a` the verifier does not see by itself that `a + b` is `b`. All three lines are needed.
With `{:induction false}` the call is the only induction (without it, Dafny's automatic induction
proves `RunAppend` from the two asserts alone). Placeholders: the guide's `Tally` over `a + b`, which
is `Tally(a) + Tally(b)`.

| Experiment | Verifier |
|---|---|
| off R6 `assert a + b == b;` | ✗ postcondition `ensures Tally(a + b) == Tally(a) + Tally(b)` |
| probe `assert (a + b)[0] == a[0];` | ✓ known |
| off R6 `assert (a + b)[1..] == a[1..] + b;` | ✗ postcondition `ensures Tally(a + b) == Tally(a) + Tally(b)` |
| off R6 `R6_concat(a[1..], b);` | ✗ postcondition `ensures Tally(a + b) == Tally(a) + Tally(b)` |

`RunAppend` is the same shape on `Run`, generalized over the start state as in R5: the recursive
call is at the next state, not at `s`.

## Part 8 · `Refund`

Statement: for a bidder `k` and ANY schedule `sched`, running `sched` and then `k`'s own
`[Begin(k), Finish(k)]` from `Init(init)` leaves `k` paid exactly the deposit:
`Got(…, k) == init[k]`. This is the "at least once" half; `EscrowCorrect` is "at most once". After
`sched`, `k` may be owed its deposit, have it in flight, or already have it (in part or in full):
`Inv` covers every case, and `Begin(k)` followed by `Finish(k)` completes whatever is left. `Refund`
opens like `EscrowCorrect`, splits the run (R6), and gets `Inv` after `Begin(k)` from the step
milestone.

`Refund` puts nothing between `k`'s two steps: re-entrant steps inside `k`'s own refund window
are `EscrowCorrect`'s business (safety). The stronger form, with any adversary steps between
`Begin(k)` and `Finish(k)`, also holds for this `Exec`: after `Begin(k)`, `owed[k]` stays 0, so the
steps in between can only move `flight[k]` into `recv[k]`. Proving it needs one more fold lemma
(that `owed[k]` stays 0 over a schedule) and is not asked here.

**R7 · a lemma call whose `ensures` has a `nat` on one side** changes the **context**: a bound.
The verifier does not know by itself that one entry is at most the sum. `TallyAt(t, j, 0)` says
`Tally(t[j := 0]) == Tally(t) - t[j] + 0`, and the left side is a `nat`, so `t[j] <= Tally(t)`.
Placeholders: the guide's `Tally` and `TallyAt` (the exercise's `Sum` and `SumUpdate`).

| Experiment | Verifier |
|---|---|
| probe `assert t[j] <= Tally(t);` | ✗ unknown |
| off R7 `TallyAt(t, j, 0);` | ✗ postcondition `ensures t[j] <= Tally(t)` |
| probe `assert Tally(t[j := 0]) >= 0;` | ✓ known |

In the exercise `Finish(k)` is refused when `flight[k] > bal`, at the state after `Begin(k)`. The
books put that state's `bal` at `Sum(owed) + Sum(flight)`; the bound you need is an entry against
its sum, and without it the verifier cannot rule the refusal out. A bound on `init` does not help:
after the adversary's schedule `bal` is no longer `Sum(init)`.

**R8 · a stepping-stone assert** changes the **context**. A recursive function on a symbolic
argument unfolds only a little by itself. On a literal start state and a literal list (R9) the
fold is computed through; on a symbolic start state `c`, `Coats(c, [Hang(h), Fetch(h)])` does
not unfold through both steps (the probe). Name the state after the first step and assert what
the one-step rest of the list is; then the step function unfolds by itself. Placeholders: any
`Cloak` `c` with a hook `h` and a coat at the desk.

| Experiment | Verifier |
|---|---|
| probe `assert Coats(c, [Hang(h), Fetch(h)]) == CoatStep(CoatStep(c, Hang(h)), Fetch(h));` | ✗ unknown |
| off R8 `assert Coats(c1, [Fetch(h)]) == CoatStep(c1, Fetch(h));` | ✗ postcondition `ensures Coats(c, [Hang(h), Fetch(h)]).desk == c.desk` |

In the exercise the stepping stone is about the run of `k`'s last step alone, from the state after
`k`'s `Begin`. `Refund` needs the split, the step milestone, the bound and the stepping stone:
without any one of them, one postcondition error at its `{`. The cases where `Begin(k)` is
refused (`owed[k]` already 0) need no step.

## Part 9 · `Exploit`

Statement: `ExecBad` is the contract with the interaction before the effect. Its `Begin(k)` pays
`owed[k]` at once (if `bal` covers it), and only its `Finish(k)`, after the call returns, sets
`owed[k]` to 0. Prove that, for two bidders who deposited 5 each, some schedule pays bidder 0 more
than 5 (`Got(…, 0) > 5`), which `Safe` forbids. Paying bidder 0 more than its deposit needs a second
`Begin(0)` before its `Finish(0)`: a re-entrant call.

**R9 · `assert P(t);` at a concrete witness** changes the **context**. The verifier never invents
a witness for `exists`; it tries only terms already in the proof. An assert about the fold at a
literal list puts the term in. The fold of a short literal unfolds by itself, and the one fact
asserted (hook 1 holds two coats) then breaks the predicate there. A wrong list gives "assertion
might not hold": the probe runs `Hang(1), Fetch(1), Hang(1)`, which leaves one coat on hook 1.
Placeholders: `Cloak([0, 0], 2)` and `Tidy(c)`: no hook holds two coats.

| Experiment | Verifier |
|---|---|
| probe `assert Coats(Cloak([0, 0], 2), [Hang(1), Fetch(1), Hang(1)]).hooks[1] == 2;` | ✗ unknown |
| off R9 `assert Coats(Cloak([0, 0], 2), [Hang(1), Hang(1)]).hooks[1] == 2;` | ✗ postcondition `ensures exists cs :: !Tidy(Coats(Cloak([0, 0], 2), cs))` |

In the exercise, assert the value of `recv[0]` after your schedule. Schedules with no re-entrancy
give "assertion might not hold": `[Begin(0)]` (one honest payment of 5), `[Finish(0)]` (a return
from a call that never began pays nobody) and `[Begin(0), Finish(0), Begin(0)]`.

## Traps

- **`Begin(k)` overwrites `flight[k]`.** The step writes `flight[k] := owed[k]`; it does not add.
  From a state your `Inv` allows where that loses money, `StepInv` fails in the `Begin` branch
  with a related location at the books or the per-bidder sum. The fix is a conjunct that excludes
  the state (role 3), not another `SumUpdate` call.
- **The "nothing owed" check is the re-entrancy guard.** A re-entrant `Begin(k)` during `k`'s own
  payment sees `owed[k] == 0` and is refused. Drop `|| s.owed[p] == 0` from `Exec` in a scratch
  copy and `StepInv` fails twice in the `Begin` branch (roles 2 and 4): the second `Begin(k)` sets
  `flight[k]` to 0, and the payment in flight vanishes. No invariant repairs that.
- **Interaction before effect pays twice.** In `ExecBad`, `owed[0]` is still 5 while bidder 0's
  first payment is being made, so bidder 0's code can call `Begin(0)` again. The honest order
  `Begin(0), Finish(0), Begin(0)` is not an attack: the second `Begin` sees `owed[0] == 0`.
- **`{:induction false}` on the milestones.** Without it Dafny proves `RunInv` from the
  `StepInv` call alone and `RunAppend` from its two asserts alone (its automatic induction supplies
  the recursive call), and an empty `Sum3` runs out of resource instead of giving a postcondition
  error. On `SumZeros` it changes nothing (automatic induction does not see that the tail of `n`
  zeros is `n - 1` zeros; it is there for uniformity). The milestones are yours to change, but the
  point is to write each induction.
- **The recursive call goes at the next state.** `RunInv(init, s, sched[1..])` is about the wrong
  state: five postcondition errors, as if the call were missing.
- **`SumUpdate` is about the sequence you pass.** Call it on `s.owed` and `s.flight` (the old
  sequences) with the new values: `Exec(s, o).owed` unfolds to `s.owed[p := 0]`, which is what its
  `ensures` mentions. Inside the guarded branch only: outside it the index is not known in range.
- **A failed clause is assumed for the clauses after it.** Dafny checks the clauses of a
  postcondition (and the `requires` of a call) one at a time, each assuming the ones before it, and
  reports every clause it cannot prove that way. The unchanged stub's `EscrowCorrect` reports five
  clauses of `Safe`. A clause that follows from an earlier failed one is not reported: with `Inv`
  missing role 4, `EscrowCorrect` names only `Sum(s.recv) + s.bal == Sum(init)`, because the books
  follow from it and `Sum3`'s `ensures`. Fix the reported clauses and re-run.
- **A literal start state unfolds; a symbolic one does not** (R8, R9). `RunBad(Init([5, 5]), w)`
  for a literal `w` is computed through, but `Run(s, [Begin(k), Finish(k)])` from the state `s`
  after `sched` stops short: `Refund` needs the stepping stone at the state after `Begin(k)`.
- **`a + b` is not known to be `b` for an empty `a`** (R6). `RunAppend` fails at its
  `if |a| == 0` line without the assert, even though the case looks trivial.
- **An entry is not known to be at most the sum** (R7). `Refund` fails without the bound:
  `Finish(k)` could be refused for all the verifier knows. The bound must be about the state where
  the check runs, not about `init`.
- **Five errors at a time.** Dafny reports at most five errors per lemma. After fixing them, the
  next ones appear.
- **A passing `assert` is a known fact for the lines after it.** Probes are cumulative: run them
  one at a time, or a probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. In `StepInv` the missing fact is usually a conjunct of `Inv` or a `SumUpdate`
  call.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a property that holds on every run but fails the step lemma | find the step and the old state that break it; add a conjunct that rules the state out | R1 |
| read which conjunct broke | the related location of the `StepInv` error | R1 |
| a per-bidder fact | `forall k :: 0 <= k < \|init\| ==> …`, with the lengths as the first conjunct | R1 |
| a step lemma over every kind of step | `match o case Begin(p) => … case Finish(p) => …`, no `case _` | R2 |
| the sum after a one-entry update | `SumUpdate(s.owed, p, v);` on the old sequence, inside the branch where the step acts | R2 |
| sums from a pointwise identity | `if \|a\| > 0 { <this lemma>(a[1..], b[1..], …); }`: one call on all the tails | R3 |
| the sum of a comprehension | `assert seq(n, f)[1..] == seq(n - 1, …);` (the shorter comprehension), then the call at `n - 1` | R4 |
| an invariant after any list of steps | `if \|cs\| > 0 { <step lemma>(…, cs[0]); <this lemma>(…, <step>(c, cs[0]), cs[1..]); }` | R5 |
| the top-level theorem | the start-state lemma, the fold lemma, then the closing lemma on the final state | W1 |
| a head-first function of `a + b` | `if \|a\| == 0 { assert a + b == b; } else { assert (a + b)[1..] == a[1..] + b; <call at the next state> }` | R6 |
| `t[j] <= Tally(t)` | the update lemma with the value 0 (its left side is a `nat`) | R7 |
| a two-step fold from a symbolic state | `var c1 := <step>(c, x); assert <fold>(c1, [y]) == <step>(c1, y);` | R8 |
| a witness for `exists sched :: …` | `assert <one fact about the run at a literal schedule>;` | R9 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
