# M271 · ReLU policy output stays within actuator limits: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes, sequences and
slices `s[1..]`, recursive functions, `forall` in specs. From M270: the interval text (`I`, `In`,
`Add`, `Scale`, `ScaleSound`), interval soundness, induction as a recursive lemma call under
`{:induction false}`, and the forall statement; R1 and R3 recap the last two on sequences. From
E142: what a shield is. **New here:** an `opaque` function used only through a given lemma (R2),
facts about the elements of a seq comprehension (W2), and chaining lemma calls so that one call's
`ensures` is the next call's `requires` (R4).

**The domain in one paragraph.** A robot's controller can be a small neural network (a policy): it
reads sensor values `x` and outputs one motor command. The motor saturates outside
`[-umax, umax]`, so before a shield (a filter between the policy and the motor that passes safe
commands and replaces unsafe ones, as in E142) or a simplex supervisor (a monitor that switches to
a trusted fallback controller) lets the policy drive, someone must show that the command stays in
range for every sensor reading the robot can see, not just the readings in a test set. The
readings are known to lie in a box: `x[k]` in the interval `B[k]`. Interval bound propagation
(IBP) pushes the box through the network once, replacing every number by an interval that is sure
to contain it: `Scale` and `Add` for the weighted sums, `ReluI` for the rectifier
`Relu(v) = max(v, 0)`. If the final interval `NetI` lies inside `[-umax, umax]`, every input in
the box is safe. The exercise proves that IBP is **sound**: each real value lies in its interval.
It never claims the intervals are tight (IBP is often loose). The model: integer (fixed-point)
weights, biases and readings, one hidden ReLU layer and one linear output; floats, rounding,
deeper networks and the shield itself are not modelled. `I`, `In` and `Add` are word for word from
M270. `Scale` is M270's `Scale` with one change, the keyword `opaque` (and a comment line saying
so); `ScaleSound` keeps M270's statement, and its body is now `reveal Scale();`. The topic's grid
definitions (`Cell`, `Adj4`, `Free`) do not appear.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M271` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and a part of a predicate in it) | what the verifier knows at the end of the lemma (or of one branch of an `if`) does not imply that `ensures`. For `In(x, a)` there are two errors, one per comparison: `a.lo <= x` and `x <= a.hi` | the lemma call that supplies the fact (R1, R2, R3) |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | at the call, the verifier does not know the callee's `requires` at these arguments | an earlier call whose `ensures` gives it (R4) |
| assertion might not hold | the asserted fact is not known there (a probe that fails) | the step that would supply it |
| Verification out of resource | the verifier gave up within the resource limit, here on products `c * x` once `reveal Scale();` exposes them | keep `Scale` hidden and call `ScaleSound` |
| Warning: the conclusion of the body of this forall statement will not be known outside the forall statement | a forall statement with no `ensures` whose body is more than one lemma call; warnings fail the checker | make the body the single lemma call, or add `ensures` |
| result of operation might violate subset type constraint for 'nat' | `-umax` with `umax: nat`: the negation is computed as a `nat` | keep such bounds `int` (as the spec does) |

---

## Part 1 · `DotSound`

Statement: for weights `w` and an input `x` inside the box `B`, the dot product `Dot(w, x)` lies
in the interval `DotI(w, B)`. Both functions peel the first term, so the proof is an induction on
`w` that peels it too: the first term from `ScaleSound`, the rest from the lemma itself at the
tails. `{:induction false}` turns off Dafny's automatic induction, so the recursive call is
yours to write.

### The induction

**R1 · a recursive lemma call `L(s[1..]);`** changes the **context**: the lemma's own `ensures`
at the tail becomes known (the induction hypothesis), once its `requires` at the tail is proved.
The recursive function (`Total` in the guide, `Dot` and `DotI` in the exercise) unfolds one level
by itself, so the hypothesis about the tail closes the goal. The `requires` at the tail
(`NonNeg(s[1..])`, in the exercise `InAll(x[1..], B[1..])`) holds with no step. Placeholders:
`s: seq<int>`, `Total`, `NonNeg`.

| Experiment | Verifier |
|---|---|
| probe `assert NonNeg(s[1..]);` | ✓ known |
| off R1 `R1_total(s[1..]);` | ✗ postcondition `ensures 0 <= Total(s)` |
| probe `assert 0 <= Total(s[1..]);` | ✓ known |

### The opaque function

**R2 · a call of a given lemma about an `opaque` function** changes the **context**: its `ensures`
at the arguments becomes known. Outside a `reveal`, the body of an opaque function is hidden, so
the verifier cannot compute it; the lemma is the only fact it gets. In the exercise, `Scale(c, a)`
hides the products `c * a.lo` and `c * a.hi`, and `ScaleSound(c, x, a)` says
`In(c * x, Scale(c, a))` when `In(x, a)`. (In M270 `Scale` is not opaque; here it is.) Products of
two unknowns (nonlinear arithmetic) are where the verifier gets lost, which is why the spec hides
them behind one proved fact. Placeholders: the opaque `Sq(v) = v * v` and its given lemma
`SqNonNeg`.

| Experiment | Verifier |
|---|---|
| probe `assert Sq(a) == a * a;` | ✗ unknown |
| off R2 `SqNonNeg(a);` | ✗ postcondition `ensures 0 <= Sq(a) + b * b` |

### Worked combination

**W1 · R1 + R2:** a sum of squares `SumSq(s)` is at least 0, by induction on `s`. When
`|s| > 0`: the first term from the given lemma (R2), the rest from the recursive call (R1). When
`|s| == 0`, `SumSq(s)` unfolds to 0 by itself.

| Experiment | Verifier |
|---|---|
| off W1 `SqNonNeg(s[0]);` | ✗ postcondition `ensures 0 <= SumSq(s)` |
| off W1 `W1_sumSq(s[1..]);` | ✗ postcondition `ensures 0 <= SumSq(s)` |

`DotSound` is W1 with `ScaleSound(w[0], x[0], B[0])` for the first term and three tails in the
recursive call. Its `ensures` is an `In`, so each missing step shows as two errors (the `lo` end
and the `hi` end), reported at the `if`.

## Part 2 · `LayerSound`

Statement: every hidden neuron lies in its interval: `InAll(Layer(W, bias, x), LayerI(W, bias, B))`.
Element `i` of `Layer` is `Relu(Dot(W[i], x) + bias[i])` and element `i` of `LayerI` is
`ReluI(Add(DotI(W[i], B), I(bias[i], bias[i])))`. The verifier reads both out of the seq
comprehensions by itself, and adding the bias and applying `Relu` keep containment by
themselves (`Relu` is monotone). What it lacks is `DotSound` for every row at once.

### One lemma, every argument

**R3 · `forall x | P(x) { L(x); }` (a forall statement)** changes the **context**: it proves the
lemma's `ensures` for an arbitrary `x` with `P(x)`, and afterwards
`forall x :: P(x) ==> (L's ensures at x)` is known. One call `L(t)` gives the fact at `t` only.
`x` may range over indices (`forall i | 0 <= i < |W|`, in `LayerSound`) or over any type
(`forall s | NonNeg(s)` here, `forall x | InAll(x, B)` in `ActuatorBound`). Placeholders:
`R1_total` as the lemma, `NonNeg` as the range.

| Experiment | Verifier |
|---|---|
| off R3 `forall s \| NonNeg(s) { R1_total(s); }` | ✗ postcondition `ensures forall s :: NonNeg(s) ==> 0 <= Total(s)` |

In the exercise the body is `DotSound(W[i], x, B);`. Its `requires` holds for every row: `Shape`
gives `|W[i]| == |x|`.

## Part 3 · `NetSound`

Statement: the command lies in the policy's interval: `In(Net(…, x), NetI(…, B))`. `Net` is the
output dot product `Dot(w2, Layer(W1, b1, x))` plus `b2`, and `NetI` the same over intervals, so
the proof is `DotSound` once more, with the hidden layer as its input and `LayerI` as its box.
That call's `requires` is `LayerSound`'s `ensures`.

### Chaining calls

**R4 · two lemma calls in a row** change the **context** in order: the first call's `ensures` is
known when the second call's `requires` is checked, not before. So the call that supplies a
`requires` comes first. Placeholders: `R1_total(s)` supplies `0 <= Total(s)`, which
`SqMono(0, Total(s))` requires.

| Experiment | Verifier |
|---|---|
| probe `assert 0 <= Total(s);` | ✗ unknown |
| off R4 `R1_total(s);` | ✗ precondition `SqMono(0, Total(s));` |

### Worked combination

**W2 · R3 + R4:** the total of the row totals is at least 0. A forall statement over the rows
gives every element of `Sums(rows)` (R3); that is the `requires` of `R1_total` at `Sums(rows)`,
so the call comes after it (R4).

| Experiment | Verifier |
|---|---|
| off W2 `forall i \| 0 <= i < \|rows\| { R1_total(rows[i]); }` | ✗ precondition `R1_total(Sums(rows));` |
| probe `assert NonNeg(Sums(rows));` | ✓ known |

`LayerSound` is W2's forall statement with `DotSound(W[i], x, B)` in the body, and `NetSound` is
W2's chain: `LayerSound` first, then `DotSound(w2, Layer(W1, b1, x), LayerI(W1, b1, B))`.

## Part 4 · `ActuatorBound`

Statement: if `NetI`'s interval lies inside `[-umax, umax]`, then every input `x` in the box gives
a command in `[-umax, umax]`. This is the certificate the supervisor checks: two comparisons on
one interval, computed once, cover infinitely many inputs. No new entry: one forall statement over
the inputs (R3), `forall x | InAll(x, B)`, with the body `NetSound(…, x, B);`. After it, `In` and
the second `requires` give the bound by themselves.

## Traps

- **`{:induction false}` on `DotSound`.** Without it, Dafny's automatic induction supplies the
  recursive call: `DotSound` with only the `ScaleSound` call verifies. The attribute makes the
  induction yours to write; the stub's empty body fails with two postcondition errors.
- **Do not reveal `Scale`.** Opaque does not lock the body: any proof may write
  `reveal Scale();`. It does not help. `reveal Scale();` with the recursive call, instead of the
  `ScaleSound` call, gives "Verification out of resource" on `DotSound`: the products `c * x` are
  back in the proof, with a sign split. Keeping the body hidden and calling `ScaleSound` keeps
  the arithmetic linear.
- **A forall statement's body is one lemma call.** Adding an `assert` in the body of
  `LayerSound`'s forall statement gives "Warning: the conclusion of the body of this forall
  statement will not be known outside the forall statement" (a failure under the checker), plus a
  no-trigger warning, and the postcondition error comes back. With more than one statement, add
  an `ensures` to the forall statement.
- **Call order.** In `NetSound`, `DotSound` on the output layer before `LayerSound` gives "a
  precondition for this call could not be proved" on the `DotSound` call: `LayerSound`'s
  `ensures` is known only after its call.
- **`umax` is an `int`.** With `umax: nat`, the `requires -umax <= …` is rejected: "result of
  operation might violate subset type constraint for 'nat'". Negating a `nat` is the topic's
  standing trap; bounds that get negated stay `int`.
- **Soundness, not tightness.** The lemmas say each value lies in its interval. A failing
  `ActuatorBound` premise does not mean the policy is unsafe: IBP intervals can be much wider
  than the true range.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a sequence (front-recursive function) | `if \|s\| > 0 { L(s[1..]); }` in a `{:induction false}` lemma | R1 |
| a fact about an opaque function | call its given lemma: `ScaleSound(c, x, a);` | R2 |
| a first-term-plus-tail induction | `if \|w\| > 0 { Given(w[0], …); L(w[1..], …); }` | W1 |
| a lemma's `ensures` at every index | `forall i \| 0 <= i < \|W\| { L(W[i], …); }` | R3 |
| a lemma's `ensures` for every input | `forall x \| P(x) { L(x); }` | R3 |
| one call's `requires` from another's `ensures` | the supplying call first | R4 |
| a fact about every element of `seq(n, i => e)` | nothing extra: element `i` unfolds to `e` | W2 |
| `-u` for a bound `u` | declare `u: int`, not `nat` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
