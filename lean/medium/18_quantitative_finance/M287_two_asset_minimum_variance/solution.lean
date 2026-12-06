/- M287 | The two-asset minimum-variance portfolio | 15-20 min | mean-variance, two-asset portfolio, variance of a portfolio, finite expectation, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_congr, generalize, mul_div_cancel₀, completing the square, linear_combination, mathlib
GOAL
  Two assets return `X ω` and `Y ω` in state `ω`; the states have weights `p ω` (MODEL below).
  The weights may be any reals: neither theorem needs `p ω ≥ 0` or `∑ ω, p ω = 1`.
  The portfolio with the fraction `w` of wealth in `X` and `1 - w` in `Y` returns `mix w X Y`.
  (1) Prove `Var(mix w) = w² Var X + (1 - w)² Var Y + 2 w (1 - w) Cov(X, Y)`.
  (2) With `A = Var X + Var Y - 2 Cov(X, Y) > 0`, prove that the weight
  `w* = (Var Y - Cov(X, Y)) / A` has the least variance of all portfolios.

GUIDE
  Entries R1–R11: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M287

/- MODEL: mean-variance over finitely many states (topic 18).
  · `Ω` is a finite type of states of the world tomorrow, and `p ω` is the weight of state `ω`.
    A probability has `p ω ≥ 0` and `∑ ω, p ω = 1`. Both theorems hold for any real weights, so
    the spec does not assume these.
  · `X ω` and `Y ω` are the returns of the two assets in state `ω`: real numbers, never floats.
  · `E p X = ∑ ω, p ω * X ω` is the expected return. `Var p X` is the variance: the expected
    squared distance of `X` from its mean. `Cov p X Y` is the covariance of `X` and `Y`.
  · A portfolio puts the fraction `w` of wealth in `X` and `1 - w` in `Y`. `w` is any real:
    `w < 0` or `w > 1` means a short sale. No transaction costs.
  · `wStar p X Y` is the minimum-variance weight. For a probability its denominator equals
    `Var p (X - Y)`, which is positive unless `X - Y` takes one value on every state of
    positive weight.
-/

-- BEGIN SPEC
/-- The expected value of `X` under the weights `p`. -/
def E {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * X ω

/-- The variance of `X`: the expected squared deviation from its mean. -/
def Var {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  E p (fun ω => (X ω - E p X) ^ 2)

/-- The covariance of `X` and `Y`. -/
def Cov {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (X Y : Ω → ℝ) : ℝ :=
  E p (fun ω => (X ω - E p X) * (Y ω - E p Y))

/-- The return of the portfolio with the fraction `w` of wealth in `X` and `1 - w` in `Y`. -/
def mix {Ω : Type} (w : ℝ) (X Y : Ω → ℝ) : Ω → ℝ :=
  fun ω => w * X ω + (1 - w) * Y ω

/-- The minimum-variance weight on `X`. -/
noncomputable def wStar {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (X Y : Ω → ℝ) : ℝ :=
  (Var p Y - Cov p X Y) / (Var p X + Var p Y - 2 * Cov p X Y)
-- END SPEC

/- SKELETON · var_portfolio   (replace `sorry` with `by`, then these steps)
  1. The portfolio's mean, as a `have`:
       hE : E p (mix w X Y) = w * E p X + (1 - w) * E p Y
     proof: unfold `E` and `mix`; move `w` and `1 - w` into their sums (two R2); merge the two
     sums; compare the sums term by term; finish with `ring`:              R1 → R2 → R3 → R4, ring
       Checkpoint: after R1 the goal is
         `∑ x, p x * (w * X x + (1 - w) * Y x) = w * ∑ ω, p ω * X ω + (1 - w) * ∑ ω, p ω * Y ω`.
       Checkpoint: without R4, `ring` stops at
         `∑ x, (p x * w * X x - p x * w * Y x + p x * Y x) = ∑ x, (w * p x * X x - w * p x * Y x + p x * Y x)`.
  2. Unfold `Var` and `Cov`, then put `hE` in (it sits inside a `fun ω => …`):          R1, R5
  3. The two means are constants: name `E p X` as `a` and `E p Y` as `b`:                    R6
       Checkpoint: the goal is then `(E p fun ω => (mix w X Y ω - (w * a + (1 - w) * b)) ^ 2) =
         ((w ^ 2 * E p fun ω => (X ω - a) ^ 2) + (1 - w) ^ 2 * E p fun ω => (Y ω - b) ^ 2) +
         2 * w * (1 - w) * E p fun ω => (X ω - a) * (Y ω - b)`.
       Checkpoint: without step 3, R1 in step 4 also unfolds the means, and the second R3
         fails with `Did not find an occurrence of the pattern`.
  4. As in step 1: unfold `E` and `mix`, three R2, two R3, then R4 and `ring`:
                                                                           R1 → R2 → R3 → R4, ring
-/
-- BEGIN SPEC
theorem var_portfolio {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (X Y : Ω → ℝ) (w : ℝ) :
    Var p (mix w X Y) =
      w ^ 2 * Var p X + (1 - w) ^ 2 * Var p Y + 2 * w * (1 - w) * Cov p X Y :=
-- END SPEC
  by
    have hE : E p (mix w X Y) = w * E p X + (1 - w) * E p Y := by
      simp only [E, mix]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      ring
    simp only [Var, Cov]
    rw [hE]
    -- WHY: without naming the means, `simp only [E]` unfolds them too and the rewrites below
    -- hit the inner sums.
    generalize E p X = a
    generalize E p Y = b
    simp only [E, mix]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    ring

/- SKELETON · min_variance   (replace `sorry` with `by`, then these steps)
  1. Expand both variances with part (1):                                                   R7
       Checkpoint: the goal is then `wStar p X Y ^ 2 * Var p X + (1 - wStar p X Y) ^ 2 * Var p Y +
         2 * wStar p X Y * (1 - wStar p X Y) * Cov p X Y ≤
         w ^ 2 * Var p X + (1 - w) ^ 2 * Var p Y + 2 * w * (1 - w) * Cov p X Y`.
  2. What `w*` satisfies, as a `have` (`A` written out):
       hw : (Var p X + Var p Y - 2 * Cov p X Y) * wStar p X Y = Var p Y - Cov p X Y
     proof: unfold `wStar`, then cancel `A`; its `≠ 0` comes from `hA`:                R1, R8, R9
       Checkpoint: after R1 the goal is `(Var p X + Var p Y - 2 * Cov p X Y) *
         ((Var p Y - Cov p X Y) / (Var p X + Var p Y - 2 * Cov p X Y)) = Var p Y - Cov p X Y`.
  3. The square, as a `have`:                                                          R9, R10
       hs : 0 ≤ (Var p X + Var p Y - 2 * Cov p X Y) * (w - wStar p X Y) ^ 2
  4. Complete the square. With `A` as above,
       Var(mix w) - Var(mix w*) = A (w - w*)² + 2 (w - w*) (A w* - (Var Y - Cov(X, Y))),
     so the goal is `hs` plus `hw` times a coefficient read off this line (sign: R11, W3):
                                                                                           R11
-/
-- BEGIN SPEC
theorem min_variance {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (X Y : Ω → ℝ)
    (hA : 0 < Var p X + Var p Y - 2 * Cov p X Y) (w : ℝ) :
    Var p (mix (wStar p X Y) X Y) ≤ Var p (mix w X Y) :=
-- END SPEC
  by
    rw [var_portfolio, var_portfolio]
    have hw : (Var p X + Var p Y - 2 * Cov p X Y) * wStar p X Y = Var p Y - Cov p X Y := by
      simp only [wStar]
      rw [mul_div_cancel₀ _ hA.ne']
    have hs := mul_nonneg hA.le (sq_nonneg (w - wStar p X Y))
    -- WHY: Var(w) - Var(w*) = A (w - w*)² + 2 (w - w*) (A w* - (Var Y - Cov)); the second
    -- term is `hw` times `2 (w - w*)`, entered with a minus sign (left - right of `hw`).
    linear_combination hs - 2 * (w - wStar p X Y) * hw

end M287

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) says variance is quadratic: `Var(sX + tY) = s² Var X + t² Var Y + 2st Cov(X, Y)`,
    because covariance is bilinear. The portfolio's mean is `w a + (1 - w) b` (with `a`, `b`
    the means of `X`, `Y`), so its deviation in state `ω` is `w (X ω - a) + (1 - w) (Y ω - b)`;
    square that inside the sum. (2) is completing the square in `w`: the variance is a parabola
    in `w` with leading coefficient `A > 0` and vertex `w*`.
H2. Every sum step is the same three moves: constants into the sums (`Finset.mul_sum`, R2),
    merge the sums (`← Finset.sum_add_distrib`, R3), compare term by term
    (`Finset.sum_congr`, R4), then `ring`. Before unfolding `E` in step 4, `generalize` the two
    means (R6). In (2): `rw [var_portfolio, var_portfolio]` (R7), `hw` by `mul_div_cancel₀`
    (R8), and finish with `linear_combination` (R11).
H3. Steps 1 and 4 of (1): `rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]`, then
    `refine Finset.sum_congr rfl (fun ω _ => ?_)` and `ring`. Step 3: `generalize E p X = a`.
    (2): `simp only [wStar]; rw [mul_div_cancel₀ _ hA.ne']` proves `hw`;
    `have hs := mul_nonneg hA.le (sq_nonneg (w - wStar p X Y))`; then
    `linear_combination hs - 2 * (w - wStar p X Y) * hw`.
-/
