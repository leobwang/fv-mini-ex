# H123 · FR-FCFS with a starvation cap: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the predicate or lemma whose name
starts with **Rn** there, or the one named here (R1 is `RelayInv` with `R1_push` and `R1_cti`; R2
is `BeltInv` with `R2_load`, `R2_ship`, `R2_safe`, `R2_plain` and `R2_cti`; R3 is `R3_remove`; R4
is `Up` with `R4_front`, `R4_append` and `R4_neighbours`; R5 is `R5_run`; W1 is `W1_start`).
Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes with update syntax
`d.(f := v)`, sequences and slices, ghost predicates and functions, `if` in a lemma body. From
M197: a ghost predicate written as `&&` lines whose frozen lemmas have empty bodies, and an
induction over a run (`decreases |ops|`, a general lemma called once at the start).
**New here:** designing an inductive invariant from counterexamples to induction; a bound that
depends on the queue position; removing one element from a sequence; order stated for every pair
of indices; a bounded response ("no request waits more than 8 cycles") stated as a safety
property, an invariant over the cycle counter, never "eventually".

**Symbols.** A DRAM bank keeps one row open in its row buffer. A request to the open row is a
**row hit**: it is served without closing and reopening a row, so it is cheaper. The controller
state is `Ctl(now, openRow, q)`: `now` is the cycle counter (a `nat`), `openRow` the open row
(`Row`: an int in `0..7`, `ROWS = 8`), and `q` the queue of at most `Q = 4` pending requests
`Req(id, row, arrival)`, oldest first; `id` is a label that nothing in the proof uses, `arrival`
is the cycle the request came in, and its **age** is `now - arrival` (an `int`: `nat` minus
`nat` is an `int` in Dafny, so a bound on it may be negative). **FR-FCFS** (first-ready,
first-come first-served) serves row hits first and otherwise the oldest request. A stream of hits
can then delay a request to another row forever (starvation), so this controller has a
**starvation cap** `STARVE = 6`. DRAM timing is abstracted away: one request is served per
cycle, with no **tRCD** (the delay from opening a row to reading it), **tRP** (the time to close,
or precharge, a row) or **tRAS** (the minimum time a row stays open); the cycle counts are
scaled-down, not real DDR4/HBM values.

| Event | Enabled when | Effect |
|---|---|---|
| `Arrive(id, row)` | `\|q\| < Q` | appends `Req(id, row, now)` at the back; time does not pass |
| `Cycle` | `\|q\| > 0` | serves index `j = Pick(s)`: `q[0]` if its age is at least `STARVE`, else the oldest row hit `FirstHit(q, openRow)` (which is `\|q\|` when there is none), else `q[0]`. The queue becomes `q[..j] + q[j + 1..]`, `openRow` becomes the served row, `now` increases by 1 |

`Enabled(s, e)` and `Next(s, e)` are the table. A run applies events `evs` in order:
`Runs(s, evs)` says each is enabled where it happens, and `After(s, evs)` is the final state.
`Safe(s)`: every queued request has age at most `STARVE + Q - 2 = 8`. `NoStarvation` says that
every run from `Ctl(0, row, [])` ends in a `Safe` state. The bound is tight (some run reaches age
8; this is not proved here).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

A step can be one line of a predicate or one `requires`: commenting it out removes that clause.
Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the part of a predicate that failed. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H123` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a stronger invariant, or a lemma call that supplies the fact |
| Related location: this proposition could not be proved | points into a predicate's body (a line of your `Inv`, the body of `Safe`): the part that does not hold | in `InvNext`: that conjunct is broken by some step from a state your `Inv` allows; add the fact that rules that state out (R1) |
| a precondition for this call could not be proved | a lemma is called where its `requires` (here `Inv(s)`) is not known; the related locations are the conjuncts | the call that establishes it first (`InvRun` before `InvSafe`) |
| cannot prove termination; try supplying a decreases clause | the recursive call is not known to be on something smaller | `decreases \|evs\|` (R5) |
| assertion might not hold | the asserted fact is not known there | the line or call that would supply it |

---

## Part 1 · `Inv`

Statement: write the body of `ghost predicate Inv(s: Ctl)`, an **inductive invariant**: it holds
in the start state `Ctl(0, row, [])` (`InvInit`), every enabled event keeps it (`InvNext`), and
it implies `Safe` (`InvSafe`). These three milestones, and `InvRun` in Part 2, are yours to
prove, change or delete; with the right `Inv` the first three verify with empty bodies. `Safe`
itself is not inductive, and a bound that is the same at every index is not inductive in place of
the indexed bound either, even with the other three conjuncts next to it.

### Reading a counterexample to induction

**R1 · a conjunct found from a counterexample to induction** changes the **context** of the step
lemma. An invariant is assumed before a step and must be proved after it. A state that satisfies
the invariant but steps out of it is a **counterexample to induction** (CTI): no run may reach
it, but the step lemma cannot tell. The error's related location names the conjunct that broke;
the fix is a fact about the old state that rules the CTI out, added as a new conjunct. In the
guide the first guess `out <= 5` is broken by `Push` from `Relay(0, 9)`; `mid <= 5` rules that out.
Placeholders: `r: Relay`, `v: int` with `v <= 5`.

| Experiment | Verifier |
|---|---|
| off R1 `&& r.mid <= 5` | ✗ postcondition `&& r.out <= 5` |
| probe `assert Relay(0, 9).out <= 5 && Push(Relay(0, 9), 0).out > 5;` | ✓ known |

### A bound that depends on the position

**R2 · a bound indexed by position** changes the **context**. When the item in front leaves
and everything behind it moves forward one place **and** ages one tick, a bound that is the same
for every place is not kept: two items that have both waited the maximum become one item over it.
Make the bound shrink with the index: `age at k <= B - k`. The item at `k + 1` moves to `k` with
one more tick, so `B - (k + 1) + 1 = B - k`, which is exactly the new bound. At `k = 0` it is the
plain bound, so the plain bound follows (`R2_safe`). Placeholders: `b: Belt`, a belt of at most
3 items; `put[k]` is when the item in slot `k` was loaded, and `B = 2`. In the guide, `BeltInv`
is the first guess `Waited2(b)` plus the indexed line; commenting the indexed line out leaves the
first guess, which `Ship` breaks.

| Experiment | Verifier |
|---|---|
| off R2 `&& (forall k :: 0 <= k < \|b.put\| ==> b.clock - b.put[k] <= 2 - k)` | ✗ postcondition `ensures BeltInv(Ship(b))` · ✗ precondition `R5_run(Move(b, ms[0]), ms[1..]);` |
| probe `assert Waited2(Ship(b));` | ✗ unknown (in `R2_plain`: the plain bound is not kept) |
| probe `assert Waited2(Belt(5, [3, 3])) && Ship(Belt(5, [3, 3])).clock - Ship(Belt(5, [3, 3])).put[0] == 3;` | ✓ known (the CTI: both items waited 2, after `Ship` one has waited 3) |

In the exercise this is the case where the cap fires. Which `B` to use, and why the shrinking
bound is still kept by the steps that do not remove the front, is yours to work out.

### Removing one element

**R3 · `s[..j] + s[j + 1..]`** changes the **context** with no step: the length drops by one,
elements before `j` keep their index, and elements after `j` move forward one index. A fact about
every index of the result splits at `j`. This is what `Cycle` does to the queue when it serves
index `j`. Placeholders: `s: seq<int>`, `j: nat` with `j < |s|`, `r` the result.

| Experiment | Verifier |
|---|---|
| probe `assert \|r\| == \|s\| - 1;` | ✓ known |
| probe `assert forall k :: 0 <= k < j ==> r[k] == s[k];` | ✓ known |
| probe `assert forall k :: j <= k < \|r\| ==> r[k] == s[k + 1];` | ✓ known |
| probe `assert forall k :: 0 <= k < \|r\| ==> r[k] == s[k];` | ✗ unknown (false after `j`) |

### Order between every pair

**R4 · order stated for every pair of indices** (`forall i, k :: 0 <= i < k < |s| ==> s[i] <=
s[k]`) changes the **context**: one instance compares any two elements directly, so a bound on
`s[0]` bounds every element, and removing an element, or appending one at least as large as every
element, keeps the order, all with no step. Order stated for neighbours only (`s[k] <= s[k + 1]`)
means the same, but `s[0] <= s[k]` from it is a chain of `k` steps: an induction the verifier does
not do. Placeholders: `s: seq<int>`, `c v: int`.

| Experiment | Verifier |
|---|---|
| off R4 `requires Up(s)` | ✗ postcondition `ensures forall k :: 0 <= k < \|s\| ==> s[k] >= c` |
| probe `assert forall j :: 0 <= j < \|s\| ==> Up(s[..j] + s[j + 1..]);` | ✓ known |
| off R4 `requires forall k :: 0 <= k < \|s\| ==> s[k] <= v` | ✗ postcondition `forall i, k :: 0 <= i < k < \|s\| ==> s[i] <= s[k]` |
| probe `assert forall k :: 0 <= k < \|s\| ==> s[k] >= c;` | ✗ unknown (in `R4_neighbours`) |
| probe `assert Up(s);` | ✗ unknown (in `R4_neighbours`: the neighbour form does not give the pairwise one) |

In the exercise this is what the case where the cap does not fire needs, whichever index
`Cycle` serves.

The SKELETON gives the roles of `Inv`'s four conjuncts, not their formulas: you find those with
R1, from the errors of `InvNext`.

## Part 2 · `NoStarvation`

Statement: `Runs(Ctl(0, row, []), evs) ==> Safe(After(Ctl(0, row, []), evs))`, for every open
row `row` and every run `evs`. It is `{:induction false}`, so the induction is yours: a helper
over every `Inv` state (the milestone `InvRun`), called once at the start state.

### Induction over a run

**R5 · a recursive lemma call over a run** changes the **context**: it is the induction
hypothesis, the lemma's `ensures` at the call's arguments. A run is consumed one event at a time,
so the call is on `ms[1..]` from the **next** state, and the lemma must be stated for every state
the invariant allows, not only the start. `decreases |ms|` is the measure: Dafny's default
compares the parameters in order, starting with the state `b`, which a move does not make
smaller. `{:induction false}` turns off Dafny's own induction, so the call is needed.
Placeholders: `b: Belt`, `ms: seq<Mv>`; `BeltRuns`/`BeltAfter` are the belt's run and end state.

| Experiment | Verifier |
|---|---|
| off R5 `decreases \|ms\|` | ✗ termination `R5_run(Move(b, ms[0]), ms[1..]);` |
| probe `assert BeltInv(Move(b, ms[0]));` | ✓ known |
| off R5 `R5_run(Move(b, ms[0]), ms[1..]);` | ✗ postcondition `ensures BeltInv(BeltAfter(b, ms))` (two errors, one per conjunct of `BeltInv`) |

The probe shows the step needs no lemma call: the verifier reads `BeltInv`'s body. In the
exercise the same holds for `InvNext`, so the call `InvNext(s, evs[0])` in `InvRun` is
documentation, not a needed step.

### Worked combination

**W1 · R2 + R5:** from an empty belt, no item has waited more than 2 ticks after any run.
`R5_run` carries `BeltInv` from the empty belt to the end of the run, and R2's indexed bound gives
`Waited2` there. An induction inside `W1_start` itself would have a hypothesis about the empty
belt only, which says nothing after the first `Load`.

| Experiment | Verifier |
|---|---|
| off W1 `R5_run(Belt(t, []), ms);` | ✗ postcondition `ensures Waited2(BeltAfter(Belt(t, []), ms))` |

`NoStarvation` is W1 with `Inv` for `BeltInv` and `Safe` for `Waited2`: `InvInit`, `InvRun` and
`InvSafe` in that order.

## Traps

- **The plain bound does not replace the indexed bound.** With a bound that is the same at every
  index in place of the indexed one, `InvNext` fails at that bound line even with the other three
  conjuncts there (R2). Added next to the indexed bound it is harmless but redundant: the indexed
  bound implies it.
- **Order for every pair, not for neighbours.** The neighbour form fails `InvNext` at the bound
  line, not at the order line: the verifier cannot chain it (R4).
- **The error points at the conjunct that broke, not at the missing one.** A missing supporting
  fact shows up as an error on a conjunct it protects. Ask which step breaks that conjunct, and
  what about the old state would prevent it (R1).
- **Cap or hit or front: the policy cases matter only through `j`.** `InvNext` needs only that
  `Cycle` serves some index `j < |q|`, and that `j == 0` when the front's age is at least
  `STARVE`. You never need to reason about `FirstHit`'s recursion.
- **Induction from the start state fails.** After one `Arrive` the queue is not empty, so a
  hypothesis about `Ctl(0, row, [])` says nothing there. State `InvRun` for every `Inv` state
  (R5, W1).
- **`decreases |evs|` on `InvRun`.** Without it the recursive call gives "cannot prove
  termination".
- **`{:induction false}` on `InvRun` and `NoStarvation`.** Without the attribute on `InvRun` (and
  with `decreases |evs|`), Dafny's own induction proves it with an empty body: still a correct
  solution, but you do not see the induction. On `NoStarvation` the attribute only stops Dafny
  from trying an induction about the start state, which would not help.
- **Calls that change nothing.** Without the `InvInit`, `InvNext` or `InvSafe` call the solution
  still verifies, because the verifier reads `Inv`'s body itself. Keep them: they name the proof
  steps, and they matter if your `Inv` ever needs a proof in `InvNext`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a supporting conjunct | read the related location in `InvNext`, add the fact about the old state that rules the CTI out | R1 |
| a bound that survives "front leaves, the rest move up and age" | `&& (forall k :: 0 <= k < \|b.put\| ==> b.clock - b.put[k] <= B - k)` | R2 |
| remove index `j` | `s[..j] + s[j + 1..]`: before `j` same index, after `j` index `+ 1` | R3 |
| a sorted sequence | `forall i, k :: 0 <= i < k < \|s\| ==> s[i] <= s[k]` (every pair) | R4 |
| append and stay sorted | the new element is at least every element | R4 |
| an induction over a run | `if evs != [] { L(next state, evs[1..]); }` with `decreases \|evs\|` and `{:induction false}` | R5 |
| a claim about the start state | a general lemma over every `Inv` state, called once at the start | W1 |
| bounded response as safety | an invariant over the cycle counter: `now - arrival <= bound` | Part 1 |
| try a checkpoint | on a copy: `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
