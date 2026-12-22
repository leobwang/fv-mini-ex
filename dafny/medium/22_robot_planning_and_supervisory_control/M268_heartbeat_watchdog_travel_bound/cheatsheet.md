# M268 · A heartbeat watchdog bounds unsupervised travel: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive functions, datatypes and
`match`, sequences and slices `s[..k]`. **New here:** a system that evolves event by event as a
fold over a sequence (a step function plus a recursive `Run`), induction on the events by a
recursive call on the prefix, `{:induction false}`, a capped quantity written with a function you
define, a ghost predicate that names an invariant, and the main idea: a bound that is true of every
reachable state but not inductive, proved through a stronger statement.

**The domain in one paragraph.** A robot's motor controller should not keep obeying a planner
that may have crashed or lost its link. So a supervisor sends heartbeats, and a watchdog between
planner and motors stops the robot once no heartbeat has come for a timeout T. ros2_control's
diff-drive controller does this with its `cmd_vel_timeout`, and PX4 has a failsafe for a lost
offboard link. The safety claim is a bound on unsupervised travel: since the last heartbeat, the
robot has moved at most VMax · T, the top speed times the timeout. A recovery planner or a
human uses that bound to know how far the robot can have strayed. The model is a named subset:
one grid axis, integer cells and ticks, T = 5 and VMax = 3, a velocity that takes effect within
the tick (no acceleration and no braking distance), and heartbeats that may be spaced arbitrarily
(none at all is allowed). Not modelled: the second axis, obstacles, clock drift, and the planner
itself (its requests are arbitrary integers). It is a safety property only, with no claim that a
heartbeat ever arrives. No definition here is shared with an earlier problem. This problem fixes
the topic's dynamics shape: a frozen step function `Step(s, e)` and a fold `Run(evs)` that
peels off the last event.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M268` checks that. To try a change to the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`), at the lemma's opening `{` | the body gives nothing that implies that `ensures` | the lemma call that supplies it (W1) |
| the same error at the `{` of `if \|evs\| > 0 {` in an induction lemma | the step from `evs[..\|evs\| - 1]` to `evs` failed: the recursive call is missing, or the statement is too weak to pass from one event to the next | add the call (R1), or strengthen the statement (R2) |
| + related location: this proposition could not be proved (pointing into a predicate's body) | the `ensures` is a named predicate, and this is the part of its body that failed. Each failing conjunct is its own error | the same as above, for that conjunct |
| Verification out of resource | Dafny gave up. Here: TravelBound without `{:induction false}`, where Dafny's own induction attempt runs too long | keep the annotation; write the induction in a helper |
| assertion might not hold | the asserted fact is not known there (a probe) | the step that would supply it |
| result of operation might violate subset type constraint for 'nat' | `-A` where `A` is a `nat` (for example `const VMax: nat := 3` and then `-VMax`) | keep such constants `int`: `const VMax := 3` |

---

## Part 1 · `TravelBound`

Statement: for every event sequence `evs`, the robot after `Run(evs)` is at most `VMax * T` cells
from `xHB`, its position at the last heartbeat: `Abs(Run(evs).x - Run(evs).xHB) <= VMax * T`. The
model is frozen. `Cmd(s, v)` is 0 once `now - lastHB >= T`, and otherwise `v` clamped to
`[-VMax, VMax]`. `Step` applies `Tick(v)` (the clock advances by one and the robot moves by `Cmd`)
or `Heartbeat` (`lastHB := now`, `xHB := x`). `Run` folds `Step` over the events, peeling off
the last one. An induction with TravelBound's own statement fails, because the bound is not kept
by one step. The proof is a helper lemma with a stronger statement, proved by induction on the
events, and then one call.

### Induction on the events

**R1 · a recursive call on the prefix, `R1_charge(us[..|us| - 1]);`** changes the **context**:
the lemma's own `ensures` for the events without the last one becomes known. That is the induction
hypothesis. `Life(us)` (like the exercise's `Run(evs)`) peels off the last event, so Dafny unfolds
it one event by itself, and the hypothesis about the state before that event gives the state
after it. `{:induction false}` on the lemma stops Dafny from finding the hypothesis on its own
(automatic induction), so the call is visibly the step. Placeholders: `us: seq<Use>`, the events
of a rechargeable torch; `Life(us)` is the torch after them, with fields `charge` and `used`.

| Experiment | Verifier |
|---|---|
| probe `assert 0 <= Life(us[..\|us\| - 1]).charge;` | ✗ unknown |
| off R1 `R1_charge(us[..\|us\| - 1]);` | ✗ postcondition `ensures 0 <= Life(us).charge` |

The probe sits just before the call. It is the hypothesis, and nothing gives it until the call
does. The one error points at `if |us| > 0 {` with the `ensures` as its related location.

### A statement strong enough to be inductive

**R2 · a stronger statement** changes the **goal**. "The meter never shows more than `Cap`"
(`Life(us).used <= Cap`) is true of every torch the events can produce, but an induction on it
alone fails. A torch with `used == Cap` and a full charge also satisfies it, and one `Shine` takes
it past `Cap`. No reachable torch looks like that, but the bound alone does not say so. The first
probe asks exactly this, for every torch and every event, and the answer is no. The fix is to
prove *more*: a second `ensures`, `used + charge == Cap`. The two together *are* kept by one event
(second probe), so the induction of R1 proves both. The step of R2 is that second `ensures`:
comment it out and the lemma states only the bound, with the same recursive call, and the step
from the prefix fails. Placeholders: `Torch(charge, used)`, `Act(t, u)` one event, `Cap = 6`.

| Experiment | Verifier |
|---|---|
| probe `assert forall t: Torch, u: Use :: t.used <= Cap ==> Act(t, u).used <= Cap;` | ✗ unknown |
| probe `assert forall t: Torch, u: Use :: t.used <= Cap && t.used + t.charge == Cap ==> Act(t, u).used <= Cap && Act(t, u).used + Act(t, u).charge == Cap;` | ✓ known |
| off R2 `ensures Life(us).used + Life(us).charge == Cap` | ✗ postcondition `ensures Life(us).used <= Cap` |

With the second `ensures` off, the one error points at `if |us| > 0 {`, with the remaining
`ensures` as its related location: the recursive call is there, but the hypothesis it gives is
too weak. Compare R1, where the same message means the call is missing.

The two probes are the test for any candidate statement P: "P of a state implies P of the next
state, for every event". When that probe is ✓ for P, the induction goes through. When it is ✗,
the candidate is too weak, even if it is true of every reachable state. In the exercise, check
your candidate the same way: by hand for each case of `Step`, or with a probe of this shape over
`St` and `Event`.

### A capped bound

**R3 · `Least(a, b)`, a function you define** (there is no standard library under the checker)
changes the **context** wherever it appears: Dafny unfolds a non-recursive function's body by
itself and splits on its `if`. So a count capped at 4, `Least(d, 4)`, is known to grow by one per
step below the cap and to stay put at the cap. R3's three `ensures` need no proof step.
Placeholders: `d: int`, the cap 4.

| Experiment | Verifier |
|---|---|
| probe `assert Least(d, 4) <= d;` | ✓ known |
| probe `assert Least(d, 4) == d;` | ✗ unknown |

The second probe fails because `d` may be above the cap.

### Worked combination

**W1 · R1 + R2:** the meter never shows more than `Cap`. `Good(t)` names the stronger statement:
the charge is not negative (R1) and `used + charge == Cap` (R2). `W1_good` proves `Good` of every
`Life(us)` by R1's induction. `W1_used` calls it, and `Good` gives `used <= Cap` with no further
step.

| Experiment | Verifier |
|---|---|
| off W1 `W1_good(us[..\|us\| - 1]);` | ✗ postcondition `ensures Good(Life(us))` · ✗ postcondition `ensures Good(Life(us))` |
| probe `assert Life(us).used <= Cap;` | ✗ unknown |
| off W1 `W1_good(us);` | ✗ postcondition `ensures Life(us).used <= Cap` |

Without the recursive call there are two errors, one per conjunct of `Good`. Each points at
`if |us| > 0 {`, with the `ensures` and that conjunct as related locations. The probe is the
point of W1: before the call to the strong lemma, the bound is not known.

The exercise is W1 with a stronger statement you choose (SKELETON step 2). Test the candidate against the three cases of `Step` as R2 does: `Tick` before the timeout,
`Tick` after it, and `Heartbeat`. Then ask, as W1 does, whether it gives `VMax * T` at
`Run(evs)` with no further step.

## Traps

- **The bound is true but not inductive.** `if |evs| > 0 { TravelBound(evs[..|evs| - 1]); }`
  fails at that `if`'s `{` ("a postcondition could not be proved on this return path"). A
  helper whose predicate is TravelBound's own bound fails the same way, at the helper's `if`.
  The verifier is right: the hypothesis allows a state with `now == lastHB` (the watchdog's
  clock reads 0) but 15 cells from `xHB`, and one tick moves it to 18.
- **Inductive is not enough: the helper must also give the constant.** A helper whose bound is
  true and inductive but keeps growing as ticks pass verifies, and TravelBound then fails with
  the stub's error: nothing limits that bound by `VMax * T`. Ask W1's last question of your
  candidate before you prove it.
- **Peel the end that `Run` peels.** `Run` is defined from `Run(evs[..|evs| - 1])`, so the
  recursive call is on `evs[..|evs| - 1]`. A call on `evs[1..]` fails at the helper's `if`: Dafny
  knows nothing linking `Run(evs)` to `Run(evs[1..])`.
- **`{:induction false}` on TravelBound.** Without it, Dafny tries an induction of its own on the
  statement, which fails slowly: the empty body gives "Verification out of resource" instead of a
  postcondition error. With it, the only induction is one you write.
- **Automatic induction can hide the step in your helper.** Leave `{:induction false}` off the
  helper and Dafny proves it with an empty body: it finds the recursive call itself. That proof
  is fine, but it hides the induction. With the annotation, the call is needed (R1).
- **Keep the constants `int`.** The spec writes `const VMax := 3`, an `int`. Declared as
  `const VMax: nat := 3`, the clamp's `-VMax` gives "result of operation might violate subset type
  constraint for 'nat'". Constants you add yourself have the same trap.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Here that is usually a statement too weak to be inductive, or a missing call.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the induction step for a fold that peels off the last event | `if \|us\| > 0 { L(us[..\|us\| - 1]); }` in a `lemma {:induction false} L(us)` | R1 |
| test whether a candidate P is inductive | probe `assert forall t, u :: P(t) ==> P(Act(t, u));`, or check each event case by hand | R2 |
| a true bound that is not inductive | prove a stronger P of every `Life(us)`, then derive the bound from P | R2, W1 |
| a quantity that grows until a cap, then stops | `function Least(a: int, b: int): int { if a <= b then a else b }`, `Least(count, cap)` | R3 |
| name the stronger statement | `ghost predicate Good(t: Torch) { … }`, `ensures Good(Life(us))` | W1 |
| get the bound back | call the strong lemma at `us`: `W1_good(us);` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
