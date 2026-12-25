# H154 · Integer trapezoidal velocity profile that stops at the goal: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `while` loops with
invariants, sequences, slices and concatenation `a + b`, recursive functions, `forall` and
`exists` in specs, ghost predicates. **New here:** induction over a front-recursive function
with `{:induction false}`, extensionality steps for concatenations and seq comprehensions, a
climbing loop with a product in its invariant, `/` and `%`, a witness for an `exists` over two
indices, and moving heavy facts out of a method into lemmas.

**The domain in one paragraph.** A motion planner that drives a robot to a goal along a straight
line usually commands a *trapezoidal velocity profile*: accelerate at the limit, cruise at the top
speed, decelerate at the limit, and arrive at rest. Plotted as speed over time it is a trapezoid
(a triangle when the distance is too short to reach the top speed). Here everything is an integer
model of that: time is ticks, the speed `vs[k]` is in units per tick, the position after tick `k`
is `vs[0] + … + vs[k]`, the acceleration limit is 1 unit per tick per tick (units chosen so) and
the speed limit is `vmax`. Speeds are `nat`, so the robot never moves backwards and cannot
overshoot; it reaches the goal exactly when `Sum(vs) == D`. `Shape` allows no plateau at speed 0,
so the robot does not wait at the start; it may stay one extra tick at rest at the end. The only
profile for `D == 0` is `[0]`. In continuous time the cruise phase absorbs any leftover distance; on
integer ticks it absorbs only multiples of the peak `p`, so the profile repeats one speed `r < p` on
the way down to absorb the remainder. A ramp up to `p` and back down covers `0 + 1 + … + p + (p - 1) +
… + 0 = p * p` units, which is why the peak is "as high as allowed" when `(p + 1) * (p + 1) > D` or
`p == vmax`. Not modelled: jerk limits, a nonzero start or end speed, and time-optimality (the spec
does not claim the profile is the fastest one). This problem uses no grid, so none of the topic's
grid definitions (`Cell`, `Adj4`, `Free`) appear; `Sum`, `Shape` and `Trapezoid` are fixed here.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H154` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return` (or the end of the body), what the verifier knows does not imply that `ensures` | the missing step: an extensionality assert (R2, R3), the recursive call (R1), the invariant (R4), the witness (R5), or a lemma call |
| Related location: this proposition could not be proved | points into the body of `Trapezoid` (or another predicate in the failing `ensures`), at the conjunct that does not hold: `Sum(vs) == D`, or the `exists` | supply that conjunct: the sum lemmas, or the witness |
| a precondition for this call could not be proved | the caller does not know the callee's `requires`, e.g. `D >= 1` for `PeakSpeed` | test the case first (`if D == 0 { … return; }`) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass, e.g. `1 <= p` with `p := 0` | fix the start value |
| assertion might not hold | the asserted fact is not known there (a probe that fails) | the step that would supply it |
| Verification out of resource (Profile) | the verifier gave up within its resource limit: too many facts at once (the five sum lemma calls on three concatenations, next to the division facts and nonlinear products) | move the sum facts into a lemma over `p`, `c`, `r` and call it once (step 5 of the SKELETON) |
| value does not satisfy the subset constraints of 'nat' | an `int` value is stored or passed where a `nat` is expected and is not known to be `>= 0`: `(D - p * p) / p` passed as `Hold`'s `c` when `p * p <= D` is not known | the fact that makes it non-negative (`PeakSpeed`'s `p * p <= D`) |
| result of operation might violate subset type constraint for 'nat' | an operation on a `nat` may go negative: `vs[k] - 1` in a spec over `seq<nat>` | add on the other side: `vs[k + 1] + 1 == vs[k]` |
| Warning: Could not find a trigger for this quantifier | an `exists` whose body is only arithmetic and lengths (`exists kp: nat, kq: nat :: kp <= kq < \|vs\| && …`); warnings fail the checker | name the body as a ghost predicate (`Shape`) and quantify over that |

---

## Part 1 · `Profile`

Statement: given the distance `D` and the speed limit `vmax >= 1`, return speeds `vs` with
`Trapezoid(vs, D, vmax)`. Read it as four facts. (1) It ends at rest and covers exactly `D`:
`vs[|vs| - 1] == 0` and `Sum(vs) == D`. (2) It never exceeds `vmax`. (3) It has the trapezoid
shape for SOME ramp end `kp` and plateau end `kq` (`Shape`): `vs[k] == k` up to `kp` (so it starts
at rest and gains 1 per tick), `vs[k] == kp` from `kp` to `kq` (a plateau only when `kp > 0`:
`kp == 0 ==> kq == 0`), then each next speed is one lower, except that at most one pair after
`kq` may be equal. (4) That `kp` is as high as allowed. `Shape` and
`Trapezoid` are ghost predicates; `Sum` is an ordinary function, but you only ever need it in
lemmas. The construction: find the peak `p`, split the rest `D - p * p` into `c` ticks at `p`
and a remainder `r < p`, and concatenate the ramp up `Up(p)`, the plateau `Hold(c, p)` and the
ramp down `Dn(p)` with one tick at speed `r` inserted (`Insert`). The HELPERS in the problem file
define those four pieces as seq comprehensions and slices; the MILESTONES state their sums and the
peak.

### Induction over a front-recursive sum

**R1 · `{:induction false}` plus a recursive call on `s[1..]`** changes the **context**: the call
adds the lemma's own `ensures` at `s[1..]`, the induction hypothesis. A front-recursive function
(`Count` here, `Sum` in the exercise) unfolds on `s` to its first element plus its value on
`s[1..]` with no step, as the probe shows, so the call is the only step. Without
`{:induction false}`, Dafny would add that hypothesis by itself and the call would teach nothing;
the milestones `SumApp`, `RampSum` and `HoldSum` carry it for the same reason, so each recursive
call you write there is a real step. Placeholders: `s: seq<nat>`, `Count(s)` = how many entries
are positive.

| Experiment | Verifier |
|---|---|
| probe `assert Count(s) == (if s[0] > 0 then 1 else 0) + Count(s[1..]);` | ✓ known |
| off R1 `R1_le(s[1..]);` | ✗ postcondition `ensures Count(s) <= \|s\|` |

### Concatenations under a front-recursive function

**R2 · `assert (a + b)[1..] == a[1..] + b;`** changes the **context**. `Count(a + b)` unfolds to
`(a + b)[0]` plus `Count((a + b)[1..])`, and the verifier does not see that `(a + b)[1..]` is
`a[1..] + b`. The assert makes it compare the two element by element (extensionality); afterwards
`Count((a + b)[1..])` can be rewritten as `Count(a[1..] + b)`, which is where an induction
hypothesis about `a[1..]` applies. The empty case is the same: with `|a| == 0`, `a + b == b` is
not known until asserted. In the exercise's `InsertSum`, the split `assert s == s[..j] + s[j..];`
is such a step too: without it (or without any one of the three sum-of-concatenation calls)
that lemma runs out of resource. Placeholders: `a b: seq<nat>`.

| Experiment | Verifier |
|---|---|
| off R2 `assert (a + b)[1..] == a[1..] + b;` | ✗ postcondition `ensures Count(a + b) == (if a[0] > 0 then 1 else 0) + Count(a[1..] + b)` |
| off R2 `assert a + b == b;` | ✗ postcondition `ensures Count(a + b) == Count(b)` |

### Seq comprehensions as concatenations

**R3 · `assert Ones(n) == [1] + Ones(n - 1);`** changes the **context**. For a comprehension
`seq(n, i => e)` the verifier knows the length and every element (the probe), but not how it
relates to the comprehension one size smaller. Asserting the equation makes it check the two
sides element by element; afterwards a front-recursive function unfolds `Ones(n)` into `1` and
`Ones(n - 1)`. The snoc form works the same way (`Ones(n) == Ones(n - 1) + [1]`), but a
front-recursive function then needs a lemma about sums of concatenations to split off the last
element. In the exercise: `Up(p) == Up(p - 1) + [p]` (snoc), `Dn(p) == [p - 1] + Dn(p - 1)` and
`Hold(c, p) == [p] + Hold(c - 1, p)` (cons). Placeholders: `n: nat`, `Ones(n)` = `n` ones.

| Experiment | Verifier |
|---|---|
| probe `assert Ones(n)[0] == 1;` | ✓ known |
| off R3 `assert Ones(n) == [1] + Ones(n - 1);` | ✗ postcondition `ensures Count(Ones(n)) == 1 + Count(Ones(n - 1))` |

### The peak: a climbing loop

**R4 · a loop that climbs while the next value fits** changes the **goal list**. The guard is
"below the cap AND the next value fits" (`k < cap && (k + 1) * (k + 2) <= n`); the invariant is
"the current value fits and is within the cap". The products stay as they are: one pass replaces
`k` by `k + 1`, and the guard has just said that `(k + 1) * (k + 2) <= n`, which is the invariant
at `k + 1` written the same way, so no arithmetic step is needed. After the loop, the negated
guard is the maximality ("the cap is reached, or the next value does not fit"), with no step, as
the probe shows. In the exercise the value is `p * p` and the loop starts at `p = 1`, so `1 <= p`
belongs in the invariant too. Placeholders: `n cap: nat`, the value `k * (k + 1)`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant k <= cap && k * (k + 1) <= n` | ✗ postcondition `ensures k <= cap && k * (k + 1) <= n` |
| probe `assert k == cap \|\| (k + 1) * (k + 2) > n;` | ✓ known |

The one `✗ postcondition` row stands for two errors, one per conjunct of that `ensures`.

### Witnesses for `exists`

**R5 · `assert Run(Ones(n), 0, n - 1);` before an `exists` goal** changes the **context**. The
verifier never invents a witness: it tries only terms already in the proof. Asserting the body at
concrete values puts the term `Run(Ones(n), 0, n - 1)` in, and the `exists` in `LongRun` follows.
A lemma call whose `ensures` mentions the term does the same. The run itself (every entry of
`Ones(n)` equals entry 0) needs no step. The witnesses sit inside a named predicate (`Run` here,
`Shape` in the exercise) because an `exists` over two numbers whose body is only arithmetic has
no trigger (Traps). Placeholders: `Run(s, a, b)` = `s` holds one value from `a` to `b`,
`LongRun(s, L)` = some run has ends at least `L` apart.

| Experiment | Verifier |
|---|---|
| probe `assert LongRun(Ones(n), n - 1);` | ✗ unknown |
| off R5 `assert Run(Ones(n), 0, n - 1);` | ✗ postcondition `ensures LongRun(Ones(n), n - 1)` |

The probe sits before the step: there the `exists` is not known yet.

### Worked combinations

**W1 · R1 + R3:** `Count(Ones(n)) == n` by induction on `n`, with `{:induction false}`. In the
case `n > 0`: write `Ones(n)` as `[1] + Ones(n - 1)` (R3), then call the lemma at `n - 1` (R1).
`HoldSum` is the same proof for `Sum` and `Hold(c, p)`.

| Experiment | Verifier |
|---|---|
| off W1 `assert Ones(n) == [1] + Ones(n - 1);` | ✗ postcondition `ensures Count(Ones(n)) == n` |
| off W1 `W1_countOnes(n - 1);` | ✗ postcondition `ensures Count(Ones(n)) == n` |

**W2 · R4 + `/` and `%`:** the largest `k` in `1 .. cap` whose `k * (k + 1)` fits in `n` (R4,
starting at 1), then the rest `n - k * (k + 1)` split into `q` blocks of `k` and a remainder `r`.
For `d > 0`, Dafny knows `x == (x / d) * d + x % d` and `0 <= x % d < d` with no step (the probe).
`q >= 0` needs the rest to be non-negative, which is the invariant's `k * (k + 1) <= n`. In the
exercise that is why `c := (D - p * p) / p` may be passed as `Hold`'s `nat` argument.

| Experiment | Verifier |
|---|---|
| off W2 `invariant 1 <= k <= cap && k * (k + 1) <= n` | ✗ postcondition `ensures 1 <= k <= cap && 0 <= q && n == k * (k + 1) + q * k + r && 0 <= r < k` |
| probe `assert n - k * (k + 1) == q * k + r && 0 <= r < k;` | ✓ known |

### Putting `Profile` together

The SKELETON's step 5 is about proof size, not a new construct. `Profile` needs two facts about
the built profile: its sum (five lemma calls) and its shape (an index argument across three
concatenated pieces, which Dafny does by itself). The sum is the heavy one: its five calls
written inline in `Profile`, next to the division facts and the nonlinear products, make the
verifier give up with "Verification out of resource (Profile)", whether the shape is asserted
there too or not. Stated as a lemma `BuildSum` over `p`, `c`, `r` (with `requires r < p`), it is
proved on its own, and `Profile` only calls it. The shape is light: `assert Shape(vs, p, p + c);`
in `Profile` verifies, and it is what puts the witness `kp = p`, `kq = p + c` for the `exists`
into the proof (R5). A separate lemma for the shape is optional.

## Traps

- **`vs[k] - 1` over `seq<nat>`.** `vs[k + 1] == vs[k] - 1` is rejected as "result of operation
  might violate subset type constraint for 'nat'" (the subtraction of two `nat`s must stay a
  `nat`). That is why `Shape` says `vs[k + 1] + 1 == vs[k]`; write your own facts the same way.
  The same goes for negating a `nat`: write `-(x as int)`.
- **An `exists` over two numbers needs a named predicate.** `exists kp: nat, kq: nat :: kp <= kq
  < |vs| && …` gives "Warning: Could not find a trigger for this quantifier", which fails the
  checker. `Trapezoid` quantifies over `Shape(vs, kp, kq)` instead, and so should your own
  `exists`.
- **`(D - p * p) / p` is an `int`.** `var c := (D - p * p) / p;` makes `c` an `int`, and passing
  it as a `nat` adds the goal `c >= 0`. That goal holds only because `PeakSpeed` ensures
  `p * p <= D`; without it: "value does not satisfy the subset constraints of 'nat'" at the call.
- **No `D == 0` case:** `PeakSpeed` requires `D >= 1`, and the call fails with "a precondition
  for this call could not be proved". `D == 0` gives `[0]`, with the witness `kp = kq = 0`; it
  is the only answer, because `Shape` allows no plateau at speed 0 (`kp == 0 ==> kq == 0`).
- **Heavy proofs belong in lemmas.** The five sum calls inline in `Profile`: "Verification out
  of resource (Profile)". The shape assert alone is fine there. The same message for `InsertSum`
  without any one of its four lines. Out of resource is not "false": it means "too much at once,
  or a missing step".
- **`{:induction false}` on the milestones.** `SumApp`, `RampSum` and `HoldSum` carry it, so the
  induction hypothesis is known only where you call the lemma on a smaller argument (R1), and
  each stub fails until you write that call. Without the attribute Dafny may add the hypothesis
  by itself and a missing call can go unnoticed.
- **The remainder is a repeat, not a new speed.** `Shape` allows at most one repeated speed
  after the plateau and no other change of pattern, so the remainder `r` goes into the ramp down
  where the ramp passes `r` (`Insert(Dn(p), p - r, r)`). When `r == 0` the insert adds one extra
  tick at rest at the end, which `Shape` allows but does not require: `[0, 1, 1, 1, 0]` (no
  repeat) is also a trapezoid for `D = 3`, `vmax = 2`. The construction inserts always, so one
  formula covers both cases.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a sequence, hypothesis at `s[1..]` | `lemma {:induction false} L(s)`, body `if \|s\| > 0 { L(s[1..]); }` | R1 |
| unfold a front-recursive `F(a + b)` | `assert (a + b)[1..] == a[1..] + b;` (and `assert a + b == b;` when `\|a\| == 0`) | R2 |
| relate a comprehension to the next smaller one | `assert Up(p) == Up(p - 1) + [p];` / `assert Dn(p) == [p - 1] + Dn(p - 1);` | R3 |
| the largest value that still fits | `while k < cap && Next(k) <= n invariant k <= cap && Cur(k) <= n { k := k + 1; }` | R4 |
| quotient and remainder | `q := x / d; r := x % d;` gives `x == q * d + r && 0 <= r < d` for `d > 0` | W2 |
| prove `exists a, b :: P(a, b)` | `assert P(t, u);` or a lemma whose `ensures` is `P(t, u)` | R5 |
| a fact Dafny proves only with too much in view | a lemma over the parameters, called once (here the sum, not the shape) | Putting `Profile` together |
| a descent over `nat` | `vs[k + 1] + 1 == vs[k]`, never `vs[k] - 1` | Traps |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
