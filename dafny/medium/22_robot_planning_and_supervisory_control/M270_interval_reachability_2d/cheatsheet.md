# M270 · Interval reachability for a 2-D integer linear plant: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes, sequences, recursive
functions, `forall` in specs. **New here:** lemma calls as the way to supply facts the verifier
cannot find alone ("Verification out of resource"), induction on a front-recursive fold with
`{:induction false}` and an explicit recursive call, and the `forall` statement that turns a lemma
about one `n` into a fact about every `n`.

**The domain in one paragraph.** A runtime-assurance supervisor has to know, before a run, where a
robot can end up. The plant is a discrete-time linear system: once per tick the state
`x = (x1, x2)` (say position and velocity, in integer units) becomes `M x + b u`, where `M` is a
2 × 2 integer matrix, `b` an integer vector and `u` the tick's input, chosen by the controller from
the interval `U`. The double integrator, `x1' = x1 + x2` and `x2' = x2 + u`, is `M = [[1, 1], [0, 1]]`,
`b = (0, 1)`. **Interval reachability** pushes a box of possible states through the same formula in
interval arithmetic: `Scale(c, a)` is the smallest interval that contains `c * x` for every `x`
in `a` (its ends are `c` times the ends of `a`, swapped when `c < 0`; it can also hold integers
that are no `c * x`, which is why `ScaleSound` proves containment only), and `Add` sums two
intervals. Iterating gives the **reach tube**
`Tube(P, B0, 0), Tube(P, B0, 1), …`, one box per tick. The claim is **soundness** (containment):
every real run stays in the tube, so a safety limit checked on the boxes holds for every run. The
boxes are not tight; they can grow much faster than the true reachable set (the "wrapping
effect"), and nothing here bounds that. Not modelled: continuous time, disturbances other than the
input, tightness, and any controller beyond "some input in `U`". The topic's grid definitions
(`Cell`, `Adj4`, `Free`) do not appear. The interval definitions follow the topic's rule for
intervals (closed integer intervals `I(lo, hi)`, a sign-split `Scale`) and are fixed here.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M270` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (+ the lemma's name) | the verifier gave up on the whole lemma: it could not decide it within the resource limit, usually because of many case splits (each `Scale`, each `Abs`) mixed with products | lemma calls that hand it each product's bound (R1); this is not a sign that the statement is false |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the missing call: the induction hypothesis (R2), or the lemma at the right `n` |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | at a lemma call, the callee's `requires` at these arguments is not known | prove it first (the induction hypothesis before the one-tick lemma), or fix a wrong argument |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary `n` | call the lemma at that `n` inside the body (R3) |
| assertion might not hold | the asserted fact is not known there (a probe that fails) | the step that would supply it |
| value does not satisfy the subset constraints of 'nat' | an argument such as `n - 1` is passed where a `nat` is expected, and it may be negative | guard the call with `if n > 0` |

---

## Part 1 · `StepSound`

Statement: from a state in box `B`, with an input in `U`, one tick lands in `StepB(P, B)`. Each
coordinate of `StepX` is a sum of three products (two matrix entries times coordinates, one entry
of `b` times the input), and each coordinate of `StepB` is the same sum in interval arithmetic.

### Supplying facts by calls

**R1 · a lemma call `L(e1, …, ek);`** changes the **goal list** and the **context**: `L`'s
`requires` at `e1 … ek` become goals right there, and its `ensures` at `e1 … ek` are known after
it. That is how a proof reuses a fact at the exact terms it needs. Each product bound alone is
easy for the verifier, which is why the given `ScaleSound` (and the guide's `AbsMulLe`) has an
empty body. A sum of several, each with its own case split (`Scale` on the sign of `c`, `Abs` on
the sign of `x`), multiplies the cases, and the verifier runs out of resources. One call per
product supplies each bound, and then only linear adding is left. Placeholders: `Abs(x)` the
magnitude, `AbsMulLe(c, x, h)`: `Abs(x) <= h` gives `Abs(c * x) <= Abs(c) * h`.

| Experiment | Verifier |
|---|---|
| probe `assert Abs(c1 * x1) <= Abs(c1) * h1;` | ✓ known |
| off R1 `AbsMulLe(c1, x1, h1);` | ✗ out of resource `R1_twoTerms` |
| off R1 `AbsMulLe(c2, x2, h2);` | ✗ out of resource `R1_twoTerms` |

The probe shows that one product's bound is known without a call; the two rows show that the sum
of two is not, unless both bounds are supplied. In the exercise, the sum has three products per
coordinate and two coordinates: six `ScaleSound` calls, each with the coefficient, the value and
the interval that value lies in (`x.x1` in `B.i1`, `x.x2` in `B.i2`, `u` in `P.U`). Without the
first (`m11`), the third (`b1`) or the sixth (`b2`) call, the lemma is out of resource again.
Without the second (`m12`), the fourth (`m21`) or the fifth (`m22`) it still verifies: the
verifier happens to find that product's sign split on its own. That is luck in its search, not a
property of the proof (see Traps); one call per product is the proof that does not depend on it.
With a wrong interval (`ScaleSound(P.m11, x.x1,
B.i2)`) the call itself fails: "a precondition for this call could not be proved".

## Part 2 · `ReachSound`

Statement: after the first `n` inputs, all in `U`, the state lies in `Tube(P, B0, n)`. `Traj` and
`Tube` are both front-recursive: the value at `n` is one tick applied to the value at `n - 1`.

### Induction on a fold

**R2 · `{:induction false}` plus a recursive call `L(…, n - 1);`** changes the **context**: the
call is the induction hypothesis, `L`'s `ensures` at `n - 1`. A front-recursive function unfolds
from `n` to `n - 1` by itself (`Total(ins, n)` is `Total(ins, n - 1) + ins[n - 1]`), so the
hypothesis at `n - 1` is what the step needs. `{:induction false}` turns off Dafny's automatic
induction, so the hypothesis exists only if you call it. The `if n > 0` keeps `n - 1` a `nat` and
leaves `n = 0` to the definitions. Placeholders: `Total(ins, n)` the sum of the first `n` entries,
all entries nonnegative.

| Experiment | Verifier |
|---|---|
| probe `assert Total(ins, n - 1) >= 0;` | ✗ unknown |
| off R2 `R2_nonneg(ins, n - 1);` | ✗ postcondition `ensures Total(ins, n) >= 0` |

The probe sits before the recursive call: there the hypothesis is not yet known.

### Worked combination

**W1 · R2 + R1:** a one-dimensional plant `x' = a * x + ins[k]` stays inside its magnitude
envelope `h' = |a| * h + m` when every input has magnitude at most `m`. Inside `if n > 0`: the
induction hypothesis at `n - 1` (R2), then the one-product lemma at the state and the envelope
after `n - 1` ticks (R1). The lemma's `requires` is exactly the hypothesis, so the order matters.

| Experiment | Verifier |
|---|---|
| off W1 `W1_envelope(a, x0, h0, m, ins, n - 1);` | ✗ precondition `requires Abs(x) <= h` |
| off W1 `AbsMulLe(a, Gain(a, x0, ins, n - 1), Env(a, h0, m, n - 1));` | ✗ out of resource `W1_envelope` |

The exercise is W1 with boxes for envelopes: the recursive call at `n - 1`, then `StepSound` (in
place of `AbsMulLe`) at `Traj(P, x0, us, n - 1)`, `Tube(P, B0, n - 1)` and the last input
`us[n - 1]`. Its `requires In(u, P.U)` at `us[n - 1]` comes from the input `requires` by itself.
Without the recursive call, the `StepSound` call fails its precondition three times, one per
interval bound of `InBox` that it reports (related locations: the lower and upper bound of `x1`
and the lower bound of `x2`, the two halves of `In`).

## Part 3 · `TubeSafe`

Statement: if every box of the tube up to `|us|` keeps `x1` at most `xmax`, then every state of
the run up to `|us|` has `x1 <= xmax`. This is how the supervisor uses the tube: check a limit on
finitely many boxes, conclude it for every run with inputs in `U`.

### From one `n` to every `n`

**R3 · a `forall` statement `forall n | R(n) ensures Q(n) { body }`** changes the **context**:
after it, `forall n :: R(n) ==> Q(n)` is known. Its goal is `Q(n)` for an arbitrary `n` with
`R(n)`, and the body proves it, typically by one lemma call at that `n`. A single call proves one
instance; the `forall` statement makes the quantified fact. Placeholders: `Total` and `R2_nonneg`
from R2.

| Experiment | Verifier |
|---|---|
| off R3 `R2_nonneg(ins, n);` | ✗ forall postcondition `ensures Total(ins, n) >= 0` |
| probe `assert Total(ins, \|ins\|) >= 0;` | ✓ known |

The probe after the statement is one instance of the fact it made. In the exercise, the body
calls `ReachSound` at `n`: the state is in the tube's box, so its `x1` is at most that box's
`i1.hi`, which the third `requires` bounds by `xmax`. The verifier chains those by itself.

## Traps

- **`{:induction false}` is why the recursive call is needed.** Without it, Dafny would supply the
  induction hypothesis of `ReachSound` itself, and a body with only the `StepSound` call verifies.
  The flag keeps the induction your step.
- **Out of resource is not "false".** The empty `StepSound` runs out of resources although the
  statement is true. The fix is to hand the verifier smaller facts (one `ScaleSound` per product),
  not to look for a counterexample.
- **Some calls happen to be redundant, and that is not stable.** In `StepSound`, dropping the
  `m12`, `m21` or `m22` call alone still verifies, because the verifier finds that one sign split
  by itself; dropping `m11`, `b1` or `b2` runs out of resources. Smaller sets behave erratically:
  some pass, some run out or time out, and adding a call to a passing set can make it fail again
  (the search is not monotone). Do not trim a proof to the calls that happen to pass today: one
  call per product is the version that does not depend on the solver's luck.
- **Each call needs the right interval.** `ScaleSound(c, v, a)` needs `In(v, a)`: `x.x1` goes with
  `B.i1`, `x.x2` with `B.i2`, `u` with `P.U`. A mix-up fails the call's precondition.
- **`n - 1` on a `nat`.** The recursive call `ReachSound(P, x0, B0, us, n - 1)` outside
  `if n > 0` gives "value does not satisfy the subset constraints of 'nat'": for `n = 0` the
  argument would be `-1`.
- **The induction hypothesis comes before the one-tick lemma.** `StepSound`'s `requires` is the
  hypothesis's `ensures`: without the hypothesis the call fails its precondition.
- **One call is one instance.** `ReachSound(P, x0, B0, us, |us|)` alone proves the last state
  only; `TubeSafe` quantifies over every `n <= |us|`, which needs the `forall` statement.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a lemma's fact at specific terms | `L(e1, …, ek);` (its `requires` are checked there) | R1 |
| a sum of products "out of resource" | one bound lemma call per product, then nothing | R1 |
| bound `c * v` for `v` in an interval `a` | `ScaleSound(c, v, a);` | R1 |
| induction on `n` for a front-recursive fold | `if n > 0 { L(…, n - 1); … }` in a `{:induction false}` lemma | R2 |
| one more tick after the hypothesis | the one-step lemma at the values after `n - 1` ticks and input `us[n - 1]` | W1 |
| a fact for every `n` from a lemma about one `n` | `forall n \| R(n) ensures Q(n) { L(…, n); }` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
