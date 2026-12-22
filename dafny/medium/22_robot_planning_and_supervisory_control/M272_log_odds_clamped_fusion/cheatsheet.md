# M272 · Clamped log-odds occupancy updates: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, sequences and slices `s[1..]`, recursive
functions, `exists` in specs. **New here:** induction on a fold that peels off the first element
and carries an accumulator (the recursive call is at the *next* accumulator), a `decreases` clause
on a lemma whose accumulator can grow, induction on two sequences in lockstep, and a witness for an
`exists`.

**The domain in one paragraph.** A mapping robot (OctoMap, and most 2-D occupancy-grid mappers)
keeps for each cell the **log-odds** `l = ln(p / (1 - p))` of the probability `p` that the cell is
occupied. In log-odds, Bayes' rule for independent readings is addition: each reading adds an
update `u` from the sensor model, positive for a **hit** (the beam ended in the cell) and negative
for a **miss** (the beam passed through it). Here `l` is scaled by 10 and rounded, so it is an
integer. Without a limit, the evidence of a thousand misses would have to be cancelled by hits
before the cell turned occupied (with OctoMap's default sensor model a hit adds about +8.5 and a
miss about −4 in these units, so that is about 470 hits), and a door that closes or a person who
steps in would show up far too late. So the sum is
**clamped** after every reading to `[LMin, LMax] = [-20, 35]`: OctoMap's default clamping
thresholds, `p` from about 0.12 to 0.97. `Upd(l, u) = Clamp(l + u)` is one reading, and
`Fold(l, us)` applies the readings `us` in order. Three facts matter to a planner that reads the
map. The value stays in range (`Bounds`). More hit evidence never lowers it (`Mono`). And, unlike
the unclamped sum, the result depends on the order of the readings (`NotCommute`), so a map built
from the same readings in a different order (two threads, a replayed log) can differ. Not
modelled: which cells a beam crosses (ray casting), the sensor model that produces `u`, real-valued
probabilities, the octree, more than one cell, and the threshold that calls a cell occupied. No
definition is word for word from an earlier problem: the topic's grid definitions (`Cell`, `Adj4`,
`Free`) do not appear. `Fold` is this problem's own, and it peels off the *first* reading, unlike
`Run` in M268 (the heartbeat watchdog), which peels off the last event.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M272` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the induction hypothesis (R1) at the right value, or a witness (R3) |
| cannot prove termination; try supplying a decreases clause | a recursive call does not make Dafny's default measure (the parameters in order) smaller | write `decreases` on what does go down, here `\|us\|` (R2) |
| decreases expression at index k must be bounded below by 0 (+ related location: "this decreases clause was not satisfied", at the parameter that is component k of the default measure: `l` in `Bounds`, `l1` and `l2` in `Mono`) | comes with the one above: component k of the default measure is an `int` that may be negative | the same `decreases` line; the message goes with it |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | at a recursive call, the lemma's `requires` at the new arguments is not known | pass the clamped value `Upd(l, us[0])`, not `l + us[0]` |
| index out of range | `us[0]` with `us` possibly empty | put the call inside `if \|us\| > 0` |
| assertion might not hold | the asserted fact is not known there: for a witness, your numbers do not do what you claim | work the folds out by hand again |

---

## Part 1 · `Bounds`

Statement: if `l` is in `[LMin, LMax]`, then `Fold(l, us)` is too, for every sequence of readings
`us`. For `us = []` this is the `requires`. Otherwise `Fold(l, us)` is `Fold(Upd(l, us[0]), us[1..])`:
the same question one reading later, at a different start value.

### Induction from the front, with an accumulator

**R1 · `{:induction false}` plus a recursive call `L(next, ds[1..]);`** changes the **context**:
the call is the induction hypothesis, `L`'s `ensures` at the next accumulator and the rest of the
sequence. Because the function peels off the first element and moves the accumulator, the
hypothesis is needed at the *next* value (`Max0(w + ds[0])` in the guide, `Upd(l, us[0])` in the
exercise), not at the current one. That works because the start value is a parameter: the lemma is
about every start value, and the call picks one. The call's `requires` at the next value is a goal
at the call. `{:induction false}` turns off Dafny's automatic induction, so the hypothesis exists
only if you call it. Placeholders: `Max0(x)` floors at 0, `Back(w, ds)` the backlog of a queue
after the net arrivals `ds` from `w`.

| Experiment | Verifier |
|---|---|
| probe `assert Back(Max0(w + ds[0]), ds[1..]) >= 0;` | ✗ unknown |
| probe `assert Max0(w + ds[0]) >= 0;` | ✓ known |
| off R1 `R1_nonneg(Max0(w + ds[0]), ds[1..]);` | ✗ postcondition `ensures Back(w, ds) >= 0` |

The first probe sits before the call: there the hypothesis is not yet known. The second is the
call's `requires` at the next value, which `Max0` gives by itself. In the exercise `Upd` clamps, so
`LMin <= Upd(l, us[0]) <= LMax` is known the same way. The call at the unclamped `l + us[0]` fails
its precondition twice (one per half of the `requires`). The call at the old value, `Bounds(l, us[1..])`,
is a hypothesis about the wrong fold, and the postcondition fails as with no call.

### Termination of a lemma with an accumulator

**R2 · `decreases |ds|` on a lemma** changes the **goal list**: every recursive call must make
`|ds|` smaller, and it is never negative. Without the line, Dafny uses its default measure, the
parameters in order. The first one is the accumulator, which the call can make larger
(`Max0(w + ds[0]) > w` when `ds[0] > 0`), so termination fails. The length of the sequence is what
goes down, as in the function's own `decreases`. In the exercise the spec region ends before the
body, so the line goes between `// END SPEC` and the `{`. Placeholders: `Back` as in R1, `Sum(ds)`
the plain sum of `ds`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases \|ds\|` | ✗ termination `R2_aboveSum(Max0(w + ds[0]), ds[1..]);` · ✗ termination `R2_aboveSum(Max0(w + ds[0]), ds[1..]);` |

The two errors are "cannot prove termination; try supplying a decreases clause" and "decreases
expression at index 0 must be bounded below by 0", both at the call. The second has a related
location, "this decreases clause was not satisfied", which points at the parameter `w` in the
signature (in the exercise, `l`). In `Mono` the default measure starts `l1, l2`, so a third error,
"at index 1", joins them, and the related locations point at `l1` and at `l2`.

## Part 2 · `Mono`

Statement: if `l1 <= l2`, `us` and `vs` have the same length, and `us[i] <= vs[i]` at every index,
then `Fold(l1, us) <= Fold(l2, vs)`. Read with `vs` as "the same scan with more hit evidence": the
cell never ends up less occupied.

### Worked combination: two sequences in lockstep

**W1 · R1 + R2 on two sequences:** a backlog that starts no lower and gets at least as much net
arrival on every tick is never lower. Inside `if |ds| > 0`, one recursive call moves *both*
accumulators to their next value and *both* sequences to their rest. All three `requires` of the
call hold by themselves: `Max0` is monotone (the first probe), the rests have equal length, and the
rests are still pointwise ordered (the second probe; the verifier rewrites `ds[1..][k]` to
`ds[k + 1]` by itself).

| Experiment | Verifier |
|---|---|
| probe `assert Max0(w1 + ds[0]) <= Max0(w2 + es[0]);` | ✓ known |
| probe `assert forall k :: 0 <= k < \|ds[1..]\| ==> ds[1..][k] <= es[1..][k];` | ✓ known |
| off W1 `W1_mono(Max0(w1 + ds[0]), Max0(w2 + es[0]), ds[1..], es[1..]);` | ✗ postcondition `ensures Back(w1, ds) <= Back(w2, es)` |

The exercise is W1 with `Upd` in place of `Max0`. `Clamp` is monotone like `Max0` (a larger sum
clamps to a value no smaller), and the verifier sees that by itself as well. The lemma's two start
values are what make the call possible: after one reading `Upd(l1, us[0])` and `Upd(l2, vs[0])`
differ even when `l1 == l2`, so a version with one start value would have no hypothesis to call.

## Part 3 · `NotCommute`

Statement: some `l` in `[LMin, LMax]` and two readings `a`, `b` give
`Fold(l, [a, b]) != Fold(l, [b, a])`. Without the clamp both would be `l + a + b`. With it, the
order matters as soon as the clamp cuts the sum in one order and not in the other.

### A witness for an exists

**R3 · `assert P(t);` before an `exists x :: P(x)` goal** changes the **context**: the verifier
never invents a witness. It only tries terms already in the proof, and the assert puts the witness
in. On short literal sequences it evaluates a fold by itself, so you do not unfold anything by
hand. A wrong witness fails at the assert, not at the `ensures`. Placeholders: `Back` as in R1;
the guide's fact is "one tick can empty a nonempty queue".

| Experiment | Verifier |
|---|---|
| probe `assert Back(4, [-6, 2]) == 2;` | ✓ known |
| probe `assert Back(4, [-3]) == 0;` | ✗ unknown |
| off R3 `assert Back(4, [-6]) == 0;` | ✗ postcondition `ensures exists w, d :: w > 0 && Back(w, [d]) == 0` |

The first probe shows the evaluation: from 4, the tick −6 floors at 0, and then +2 gives 2. The
floor cut the sum, and the other order, `[2, -6]`, gives 0. In the exercise the clamp has two ends;
pick the numbers so that one of them cuts. Readings that never reach an end (`l = 0`, `3` and `-4`)
fail at your assert. A good pair at `l = 100` passes the assert, but the `ensures` fails, since
`100 > LMax`.

## Traps

- **`{:induction false}` is the only thing that keeps the induction yours.** Remove it and add
  `decreases |us|` (the line you need anyway), and Dafny proves `Bounds` and `Mono` with empty
  bodies: its automatic induction assumes the `ensures` at every shorter `us` and any start
  value, so it finds the hypothesis at `Upd(l, us[0])` by itself. Without the `decreases` line it
  fails, because it then uses the default measure, which starts with the accumulator. The same
  holds for a helper lemma that restates `Bounds` or `Mono` without the attribute: it verifies
  with an empty body, and calling it closes the spec lemma, but then Dafny did the induction, not
  you. The exercise is the recursive call.
- **The default `decreases` starts with the accumulator.** A lemma `L(l: int, us: seq<int>)` gets
  the measure `l, us`, and the call at `Upd(l, us[0])` can raise `l`: "cannot prove termination".
  Add `decreases |us|` after `// END SPEC`. `Fold` itself has the same line in the spec for the
  same reason.
- **The hypothesis at the wrong value.** `Bounds(l, us[1..])` type-checks and its `requires`
  holds, but it says something about `Fold(l, us[1..])`, which is not `Fold(l, us)`. The
  postcondition fails as if there were no call.
- **The clamp is what keeps the hypothesis's `requires`.** At `l + us[0]` the call's precondition
  fails: unclamped, the next value can leave `[LMin, LMax]`.
- **The call needs `if |us| > 0`.** Alone, `us[0]` is "index out of range" for `us = []`.
- **"Updates commute" is false here.** It holds for the plain sum `l + Σ us`, not once every
  step is clamped. A witness must make the clamp cut in one order only, and its start value must
  be in `[LMin, LMax]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a fold that peels off the first element | `if \|us\| > 0 { L(Upd(l, us[0]), us[1..]); }` in a `{:induction false}` lemma | R1 |
| the hypothesis at the right value | the call's accumulator is the fold's next value, `Upd(l, us[0])`, not `l` | R1 |
| termination when the accumulator can grow | `decreases \|us\|` between `// END SPEC` and `{` | R2 |
| two sequences read in lockstep | one call: both next values, both rests `us[1..]`, `vs[1..]` | W1 |
| prove `exists x, y, z :: P(x, y, z)` | `assert` the fact at your numbers: the verifier never invents a witness | R3 |
| evaluate a fold on a short literal | nothing: `Fold(0, [a, b])` is computed by itself | R3 |
| order matters under a clamp | start near an end; let one reading reach the end before the other | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
