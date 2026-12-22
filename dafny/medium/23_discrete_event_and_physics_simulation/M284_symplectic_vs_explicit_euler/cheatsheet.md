# M284 · Semi-implicit Euler keeps a shadow energy; explicit Euler blows up: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is `R1_hop`, R2 `R2_square`, R3 `R3_beyond`, R4 `R4_factor`, W1 `W1_above`,
W2 `W2_law`, W3 `W3_beyond`). Toggle its step and watch the same errors appear. Generic annotations
are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes, recursion.
**New here:** induction along a run of n steps, an inequality proved by naming a perfect square, a
number computed from a bound as the witness of an `exists`, and helping the verifier with a product
of two unknowns (nonlinear arithmetic).

**Symbols.** The mass is 1 and the time step is 1, so the acceleration equals the force `-k*x`, and
one step adds a velocity to a position without a factor. All numbers are integers: there is no
rounding, and every statement is exact.

| Name | Meaning |
|---|---|
| `PV(x, v)` | the state: position `x`, velocity `v` |
| `k` | the stiffness of the spring |
| `Sym(k, s)` | one step of semi-implicit (symplectic) Euler: `v' = v - k*x`, then `x' = x + v'` |
| `Exp(k, s)` | one step of explicit Euler: `x' = x + v`, `v' = v - k*x`, both from the old state |
| `SymN(k, s, n)`, `ExpN(k, s, n)` | the state after `n` steps from `s` |
| `E(k, s)` | `k*x*x + v*v`, twice the energy of the spring |
| `Q(k, s)` | `k*x*x - k*x*v + v*v`, the shadow energy: a nearby quantity that `Sym` keeps exactly |
| `Pow(b, n)` | `b` to the power `n` |

What the four lemmas say, for `k = 1` from `PV(1, 0)`:

| Steps | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| `Sym`: state | (1, 0) | (0, -1) | (-1, -1) | (-1, 0) |
| `Sym`: `Q`, `E` | 1, 1 | 1, 1 | 1, 2 | 1, 1 |
| `Exp`: state | (1, 0) | (1, -1) | (0, -2) | (-2, -2) |
| `Exp`: `E` | 1 | 2 | 4 | 8 |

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M284` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures` | the recursive call (R1), or a lemma call that supplies the fact (R3) |
| Verification out of resource (`Name`) | the verifier gave up on that lemma, with no hint which goal was hard. In nonlinear arithmetic it usually means that a fact is missing | name a square (R2), state the sign of a factor (R4), call the lemma that supplies the fact |
| Verification of `Name` timed out after 30 seconds (the limit can be increased …) | the same as out of resource: the verifier gave up, only by the clock. On this problem the fact is missing; a higher limit does not supply it | as for out of resource; do not raise the limit |
| cannot prove termination; try supplying a decreases clause | the recursive call does not make the default measure smaller | `decreases n` (R1) |
| decreases clause might not decrease | the recursive call does not make the given measure smaller | pass `n - 1` |
| value does not satisfy the subset constraints of 'nat' | a value that may be negative is used as a `nat` | a guard `if n > 0`, or a case for a negative bound (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `ShadowConserved`

Statement: `Q` has the same value after `n` steps of `Sym` as at the start, for every stiffness,
start state and `n`.

**R1 · the recursive call along a run, and `decreases n`** change the **context** and the **goal
list**. The call adds the lemma's `ensures` for the rest of the run: the induction hypothesis. The
rest of the run starts at the state after one step, because `HopN` (like `SymN`) takes its first
step at the front. The call must also make the lemma's measure smaller. The default measure is the
parameters in order, so the state comes first, and the state after a step is not a part of the
state before it. With `decreases n` the only question is `n - 1 < n`. (In the exercise the clause is
given, in the spec.) That a single step keeps the quantity is a polynomial identity, which the
verifier proves by itself. `R1_hop` carries `{:induction false}`, which turns off Dafny's automatic
induction; without it Dafny makes the call by itself. Placeholders: `p: Spot` with column `a` and
row `b`; `Hop(p)` is `Spot(a + 1, b + 2*a + 1)`; `Gap(p)` is `b - a*a`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases n` | ✗ termination `if n > 0 { R1_hop(Hop(p), n - 1); }` |
| probe `assert Gap(Hop(p)) == Gap(p);` | ✓ known |
| probe `assert n > 0 ==> HopN(p, n) == HopN(Hop(p), n - 1);` | ✓ known |
| probe `assert n > 0 ==> Gap(HopN(Hop(p), n - 1)) == Gap(Hop(p));` | ✗ unknown |
| off R1 `if n > 0 { R1_hop(Hop(p), n - 1); }` | ✗ postcondition `ensures Gap(HopN(p, n)) == Gap(p)` |

The three probes are the whole proof: the first two links are known, and the third is the induction
hypothesis, which only the call supplies.

## Part 2 · `Bounded`

Statement: for `k = 1`, `E` stays at most `2 * Q(1, s)` along the whole run, where `s` is the start.
So `x*x + v*v` is bounded by a number that does not depend on `n`: the orbit never leaves a fixed
disc.

**R2 · `var d := …; assert d * d >= 0;`** changes the **context**. The goal is an inequality between
two quadratics. Subtract the two sides on paper and complete the square. Here the right side minus
the left is `4*a*a - 4*a*b + b*b`, which is `d * d` for `d = 2*a - b`. The verifier can multiply out
(first probe), but it does not guess which square to look at (second probe). The assert is trivially
true; its use is that it puts that square into the proof. Placeholders: `Len2(p)` is `a*a + b*b`,
`Lean(p)` is `a + 2*b`.

| Experiment | Verifier |
|---|---|
| probe `assert 5 * Len2(p) - Lean(p) * Lean(p) == 4 * p.a * p.a - 4 * p.a * p.b + p.b * p.b;` | ✓ known |
| probe `assert 5 * Len2(p) - Lean(p) * Lean(p) >= 0;` | ✗ unknown |
| off R2 `var d := 2 * p.a - p.b; assert d * d >= 0;` | ✗ postcondition `ensures Lean(p) * Lean(p) <= 5 * Len2(p)` |

**W1 · R1 + R2:** every spot that hopping reaches lies on or above a slanted line of slope `m`. The
line is given by the start spot alone. First the conserved quantity: calling `R1_hop` for this run
turns `Gap` at the end into `Gap` at the start. What is left is an inequality about the last spot `q`
alone, `4*q.a*q.a >= 4*m*q.a - m*m`, and the difference of its sides is a square (R2).

| Experiment | Verifier |
|---|---|
| off W1 `R1_hop(p, n);` | ✗ postcondition `ensures 4 * HopN(p, n).b >= 4 * Gap(p) + 4 * m * HopN(p, n).a - m * m` |
| probe `assert Gap(q) == Gap(p);` | ✓ known |
| off W1 `var d := 2 * q.a - m; assert d * d >= 0;` | ✗ out of resource `lemma W1_above(p: Spot, n: nat, m: int)` |

The exercise has the same two parts, with its own quantity and its own square.

## Part 3 · `ExplicitGrows`

Statement: `n` steps of `Exp` multiply `E` by exactly `Pow(1 + k, n)`.

The proof is R1's induction again. **W2** shows it for a quantity that is multiplied, not kept.

**W2 · R1 with a factor:** `Mix` sends `Spot(a, b)` to `Spot(a + 2*b, 2*a + b)`, so the sum `a + b` is
multiplied by 3 (the probe in `W2_law`). `W2_law` collects the factors in `Triple(n)`: the induction
hypothesis gives `Triple(n - 1)` times the sum after one step, and `Triple(n)` unfolds once by
itself. Placeholders: `Sum(p)` is `a + b`; `MixN(p, n)` is `n` times `Mix`; `Triple(n)` is 3 to the
power `n`.

| Experiment | Verifier |
|---|---|
| probe `assert Sum(Mix(p)) == 3 * Sum(p);` | ✓ known |
| off W2 `if n > 0 { W2_law(Mix(p), n - 1); }` | ✗ postcondition `ensures Sum(MixN(p, n)) == Triple(n) * Sum(p)` |

## Part 4 · `ExplicitBlowsUp`

Statement: for `k >= 1` and any start state except rest, and for every number `B`, some number of
steps brings `E` above `B`. This is the opposite of `Bounded`: no bound works.

**R3 · a number computed from the bound, as a witness** changes the **context**. The verifier never
invents the `n` of an `exists`. Compute one from `B` and mention the goal's term at it (here the
lemma call does that). Two details. `var n: nat` adds the goal that the value is not negative, and
`B` may be negative, so treat that case apart. And `Tri(n)` for an unknown `n` does not unfold to a
number: a lemma with a simple lower bound, `Tri(n) >= n`, says that it is large enough. Such a
lemma needs only an empty body: Dafny's automatic induction proves it. Placeholders: `Tri(n)` is
`1 + 2 + … + n`, `B: int`.

| Experiment | Verifier |
|---|---|
| probe `assert n > B;` | ✓ known |
| probe `assert Tri(n) > B;` | ✗ unknown |
| off R3 `TriBig(n);` | ✗ postcondition `ensures exists n: nat :: Tri(n) > B` |

**R4 · the sign of a factor, as an assert** changes the **context**. A product `m * e` with `m >= 0`
is at least `m` only if `e >= 1`. When `e` is a weighted sum of squares, that holds because its
weights are at least 1 and the spot is not `Spot(0, 0)`. The verifier proves it when asked, but does
not find it in the middle of a proof about the product. The assert makes it a separate, small goal.
Placeholders: `Cost(c, d, p)` is `c*a*a + d*b*b`; `Triple(n)` is 3 to the power `n`.

| Experiment | Verifier |
|---|---|
| probe `assert Triple(n) > B;` | ✓ known |
| off R4 `assert Cost(c, d, p) >= 1;` | ✗ out of resource `lemma R4_factor(n: nat, B: int, c: int, d: int, p: Spot)` |

**W3 · R3 + W2:** from a spot with a positive sum, W2's quantity exceeds every bound `B`. Choose `n`
from `B` (R3), get the exact value from the law (`W2_law`), and the size of the factor from a lower
bound (`TripleBig`, which says `Triple(n) > n`). Here `Sum(p) >= 1` is given, so no R4 step is
needed.

| Experiment | Verifier |
|---|---|
| off W3 `W2_law(p, n);` | ✗ postcondition `ensures exists n: nat :: Sum(MixN(p, n)) > B` |
| off W3 `TripleBig(n);` | ✗ postcondition `ensures exists n: nat :: Sum(MixN(p, n)) > B` |
| probe `assert Sum(MixN(p, n)) >= Triple(n);` | ✓ known |

The exercise combines W3's plan (law, size of the factor, `n` from `B`) with R4.

## Traps

- **`{:induction false}` on `ShadowConserved` and `ExplicitGrows`.** Without it Dafny guesses the
  induction and proves both with an empty body. With it the induction hypothesis exists only where
  you write the recursive call. A lemma of your own has no such attribute, so there the automatic
  induction works for you.
- **The rest of the run does not start at `s`.** `ShadowConserved(k, s, n - 1)` is a legal call and a
  true fact, but about a run that starts one step too early; the postcondition still fails.
- **"Out of resource" or a 30-second timeout is not a reason to wait, to raise the limit or to
  simplify the statement.** An incomplete `Bounded` ends in one or the other, with the error at the
  lemma's name and no related location. Which of the two you get says nothing about how close you
  are: with `var t := SymN(1, s, n);` alone it is the timeout, with an empty body out of resource.
  Look for the missing fact on paper.
- **Name the number under the square.** In `Bounded`, stating the whole difference as `d * d` with a
  named `d` verifies. The same equation with the product written out, `(…) * (…)`, runs out of
  resource: the verifier multiplies it out, and the square is gone. An equation that only expands
  `d * d` into its three terms is not enough either; `assert d * d >= 0;` is the fact that counts.
- **The bound needs a small stiffness.** `Bounded` is about `k = 1`. `ShadowConserved` holds for
  every `k`, but for `k >= 4` the shadow energy no longer bounds the state: for `k = 4` from
  `PV(1, 0)` the positions are 1, -3, 5, -7, …
- **`B` may be negative.** `var n: nat := B;` fails with "value does not satisfy the subset
  constraints of 'nat'".
- **A lower bound for `Pow` needs `b >= 2`.** For `b = 1` the power stays 1, and a lemma that claims
  growth for `b >= 1` fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on the number of steps | under `if n > 0`, the call at (state after one step, `n - 1`), with `decreases n` | R1 |
| what a run keeps, for one given run | call the conservation lemma at `(p, n)` | W1 |
| an inequality between two quadratics | subtract, complete the square, `var d := …; assert d * d >= 0;` | R2 |
| a quantity multiplied by every step | the same induction; the factors collect in a power function | W2 |
| "a multiplied quantity exceeds every bound" | the law at a chosen `n`, then a lower bound for the factor | W3 |
| "exceeds every bound" | `var n: nat := if B < 0 then … else …;`, then a lemma that bounds the goal's term at `n` | R3 |
| a lower bound for a recursive function | a lemma of your own with an empty body (automatic induction) | R3 |
| a product is at least one of its factors | assert that the other factor is `>= 1` | R4 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
