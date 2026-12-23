# M266 · First conflict between two agents' plans: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, datatypes, sequences, `for`
loops with invariants, `forall` in specs. **New here:** postconditions quantified over every
tick `u: nat` (an infinite horizon), a scan that returns at the first bad tick, and the horizon
step: one `assert` at the last tick that differs, so that a `forall` known for the ticks before
the horizon covers every tick.

**The domain in one paragraph.** In multi-agent path finding (MAPF) several robots share a grid,
and each has a plan: the cell it occupies at every tick (one time step). Plans are made one robot
at a time, so a planner must check two plans against each other. Conflict-based search (CBS), the
standard MAPF algorithm, asks exactly this exercise's question: at which tick do the two plans
first collide? Two kinds of collision count. A **vertex conflict**: both robots are in the same
cell at tick `t`. A **swap conflict**: they trade cells between `t` and `t + 1`, so they pass
through each other on the way. A robot whose plan has ended waits at its goal forever
(wait-at-goal semantics, `Pos`), so a conflict may happen long after one plan ended: a robot can
drive into another robot parked at its goal. That is why the postconditions range over every tick
`u: nat`, not just the ticks inside the plans. The model: `Cell(r, c)` over integers, a plan
`seq<Cell>` with at least one cell. `Cell` (with its comment) is word for word the text of E140
(Grid neighbours, 4-connected) and the topic's other grid problems; `Pos` and `ConflictAt` are
fixed here, and the reservation-table problem of this topic reuses them. Not modelled: robot size,
following conflicts (entering a cell another robot is just leaving), more than two robots, and
whether a plan is a legal path (each step to a neighbouring cell or a wait in place): a conflict
check does not need it.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M266` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

In the generic text below (the verifier-output table and the final table), `Bad(u)` stands for any
predicate on ticks `u: nat` that code may call: `ConflictAt(a, b, u)` in the exercise,
`Hot(s, u, cap)` in the guide. `h` is the horizon: from tick `h - 1` on, `Bad` no longer changes.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return`, what the verifier knows does not imply that `ensures`. Each failing `ensures` is reported once, at one return path, even when several paths fail it | the missing invariant (R1), or the horizon step before `return None;` (R2) |
| assertion might not hold | the asserted fact is not known there. On the horizon step: the loop never checked tick `h - 1` (it stopped too early), or there is no invariant | make the loop check the horizon tick (the first tick from which nothing moves), and keep the invariant |
| this invariant could not be proved to be maintained by the loop | one pass of the body can reach its end without the invariant holding for `i + 1` | the test that returns at a conflict, before the end of the body |
| this loop invariant could not be proved on entry | the invariant is false before the first pass. Here: an untyped `forall u ::` ranges over negative `u` too, where nothing is known | bind `u: nat` |
| value does not satisfy the subset constraints of 'nat' | an `int` is passed where a `nat` is expected: `ConflictAt(a, b, u)` with an untyped bound variable `u` (it is an `int`) | `forall u: nat :: …` |
| possible violation of postcondition of forall statement | a `forall u: nat \| u >= h ensures !Bad(u) { }` statement whose body does not prove `!Bad(u)` | put the step in its body (see R2) |

---

## Part 1 · `FirstConflict`

Statement: return `Some(t)` when `t` is the first tick at which the two agents conflict, and
`None` when they never conflict. The `ensures` pin the result down: `None` promises "no conflict
at any tick `u: nat`", and `Some(t)` promises a conflict at `t` and none before it. `Pos` and
`ConflictAt` are ordinary functions, so the code may call `ConflictAt(a, b, i)` directly. The
point of the exercise is the end: "never" is a statement about infinitely many ticks, and the
loop can only check finitely many.

### The scan

**R1 · the invariant `forall u: nat :: u < i ==> !Hot(s, u, cap)`** changes the **goal list**. It is the
postcondition "nothing bad before `k`" with `k` replaced by `i`, in index form: with a bound
`u < i` (not a slice), so it matches the `ensures` term for term. At `return i` every `ensures` is
a goal: the invariant gives the ticks before `i`, the test that just failed gives tick `i`, so
the early return needs no proof step. Bind the tick as `u: nat`: `Hot` (and `ConflictAt`) take a
`nat`, and an untyped `u` is an `int`. Placeholders: `s: seq<int>` (a setpoint schedule),
`Hot(s, t, cap)` = the setpoint at hour `t` is above `cap`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant forall u: nat :: u < i ==> !Hot(s, u, cap)` | ✗ postcondition `ensures forall u: nat :: u < k ==> !Hot(s, u, cap)` · ✗ postcondition `if Hot(s, i, cap) { return i; }` |
| probe `assert !Hot(s, i, cap);` | ✗ unknown |
| probe `assert forall u: nat :: u < i + 1 ==> !Hot(s, u, cap);` | ✓ known |

The two `✗ postcondition` items are one error: it points at the `return i` with the `ensures` as
related location (Dafny reports it at one return path). The probes sit before and after the test:
before it, hour `i` is unknown; after it, the invariant for the next pass is known.

### The horizon

**R2 · `assert !Hot(s, |s| - 1, cap);` (the horizon tick)** changes the **context**. From hour
`|s| - 1` on the setpoint is held, so every later hour looks the same. The verifier knows that by
itself: `Hold`'s body unfolds at any hour (first probe). What it lacks is "hour `|s| - 1` is not
hot". The `requires` says so, but a `forall` fact is used only at terms already in the proof, and
no term mentions hour `|s| - 1`. The assert mentions it; then every hour `u: nat` is covered,
`u < |s|` by the `requires` and `u >= |s|` because it looks like hour `|s| - 1`.
Placeholders: as R1.

| Experiment | Verifier |
|---|---|
| probe `assert Hot(s, \|s\| - 1, cap) == Hot(s, \|s\| + 7, cap);` | ✓ known |
| probe `assert !Hot(s, \|s\| + 7, cap);` | ✗ unknown |
| off R2 `assert !Hot(s, \|s\| - 1, cap);` | ✗ postcondition `ensures forall u: nat :: !Hot(s, u, cap)` |

The two probes are the whole story: hour `|s| + 7` is known to equal hour `|s| - 1`, yet neither
is known to be cool until the step. The same step written as a `forall` statement also works:
`forall u: nat | u >= |s| ensures !Hot(s, u, cap) { assert Hot(s, u, cap) == Hot(s, |s| - 1, cap); }`.
With an empty body it fails ("possible violation of postcondition of forall statement"), for the
same reason.

### Worked combination

**W1 · R1 + R2:** the first hour, ever, at which the setpoint is above `cap`. Scan the hours
`0 .. |s| - 1` with R1's invariant and return `Just(i)` at the first hot one; after the loop, the
R2 step turns "every hour before `|s|`" into "every hour"; then return `Nothing`. `Maybe<T>` is
the guide's optional result (`Nothing` or `Just(v)`), like the exercise's `Option<T>`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall u: nat :: u < i ==> !Hot(s, u, cap)` | ✗ postcondition `forall u: nat :: u < r.v ==> !Hot(s, u, cap)` · ✗ postcondition `if Hot(s, i, cap) { return Just(i); }` · ✗ assertion `assert !Hot(s, \|s\| - 1, cap);` · ✗ postcondition `return Nothing;` |
| probe `assert forall u: nat :: u < \|s\| ==> !Hot(s, u, cap);` | ✓ known |
| probe `assert forall u: nat :: !Hot(s, u, cap);` | ✗ unknown |
| off W1 `assert !Hot(s, \|s\| - 1, cap);` | ✗ postcondition `return Nothing;` |

Without the invariant there are three errors: the `Just` postcondition at `return Just(i)`, the
horizon step itself (tick `|s| - 1` is no longer known), and the `Nothing` postcondition. The two
probes after the loop show the gap R2 closes: the invariant at `i = |s|` is known, "every hour"
is not.

The exercise is W1 with two plans, and what changes is the horizon. W1 has one schedule, and its
last entry is the last hour that differs. With two plans, find the first tick from which neither
agent moves again, and check that `ConflictAt` stays the same from there on: its swap clause
reads tick `u + 1` as well as tick `u`. Then make sure the loop really checks that tick.

## Traps

- **Bind the tick as `u: nat`.** `invariant forall u :: u < i ==> !ConflictAt(a, b, u)` makes `u`
  an `int` (the same happens to any untyped bound variable). Dafny then reports "value does not satisfy the subset constraints of 'nat'"
  at the argument `u` and "this loop invariant could not be proved on entry" (for negative `u`
  nothing is known). The postconditions already write `u: nat`; copy that.
- **The horizon is the longer plan, and the loop must check the horizon tick itself.** A loop
  that stops one tick early leaves the horizon tick unchecked: the horizon step fails with
  "assertion might not hold". A horizon taken from the shorter plan makes the step pass (it is
  about that tick), but the robot with the longer plan still moves after it, so `return None;`
  fails its postcondition.
- **"Never" needs the horizon step.** Without it, `return None;` gets "a postcondition could not
  be proved on this return path", although the code is right: the invariant knows the ticks
  `u < h`, and a `forall` is used only at ticks already mentioned (R2).
- **A `nat` argument computed from an `int` local.** Here `var h := …;`, built from the lengths
  `|a|` and `|b|`, is an `int`, so passing `h - 1` to `ConflictAt` (a `nat` parameter) adds the
  goal `h - 1 >= 0`. Here the verifier proves it from `requires |a| >= 1 && |b| >= 1`, and
  writing `var h: nat := …` changes nothing. A horizon that may be 0 (for example
  `|a| + |b| - 2`) fails it: "value does not satisfy the subset constraints of 'nat'" at `h - 1`.
- **Invariants in index form.** Write `forall u: nat :: u < i ==> …`, not a statement about a
  slice `a[..i]`: the index form is the `ensures` with `r.value` replaced by `i`, so the verifier
  matches the two term for term and the early `return Some(i)` needs no proof step.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "nothing bad at any tick before `i`" | `invariant forall u: nat :: u < i ==> !Bad(u)` (bind `u: nat`) | R1 |
| report the first bad tick | `for i := 0 to h` with `if Bad(i) { return Some(i); }`, then `return None;` | R1, W1 |
| prove "tick `i` is bad" at `return Some(i)` | nothing: the test that just failed says it | R1 |
| the horizon of wait-at-goal plans | `h - 1` = the first tick from which neither agent moves again (every tick `>= h - 1` looks the same) | R2 |
| "not bad before `h`" to "never bad" | after the loop, `assert !Bad(h - 1);` | R2, W1 |
| the same as a `forall` statement | `forall u: nat \| u >= h ensures !Bad(u) { assert Bad(u) == Bad(h - 1); }` | R2 |
| an optional result | `Some(i)` / `None`; read `r.value` only under `r.Some?` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
