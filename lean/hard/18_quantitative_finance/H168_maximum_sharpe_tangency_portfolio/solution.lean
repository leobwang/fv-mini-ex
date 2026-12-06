/- H168 | The tangency portfolio maximises the Sharpe ratio | 1-1.5 h | mean-variance, Sharpe ratio, tangency portfolio, covariance matrix, Matrix.PosDef, inverse matrix, dotProduct, mulVec, Cauchy-Schwarz, completing the square, generalize, nlinarith, Real.sqrt, div_le_iff₀, milestones, mathlib
GOAL
  `k` risky assets have expected excess returns `e` (expected return minus the riskless rate) and a
  positive-definite covariance matrix `S` (MODEL below; `⬝ᵥ` is the dot product, `S *ᵥ w` the
  matrix-times-vector product, `S⁻¹` the inverse matrix). The Sharpe ratio of a portfolio `w` is
  `sharpe S e w = (w ⬝ᵥ e) / √(w ⬝ᵥ (S *ᵥ w))`. Prove: (a) every portfolio `w` has
  `sharpe S e w ≤ √(e ⬝ᵥ (S⁻¹ *ᵥ e))`; (b) the portfolio `S⁻¹ *ᵥ e` (the tangency portfolio, up to
  scale) attains that bound; (c) scaling a portfolio by `c > 0` (more or less leverage) leaves its
  Sharpe ratio unchanged. The spec of (a) assumes `e ≠ 0` and `w ≠ 0` only to shorten the proof:
  if either is `0` the ratio is `0` (Lean's `x / 0 = 0`) and the bound holds anyway.

GUIDE
  Entries R1–R33: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H168

open Matrix

/- MODEL: mean-variance with a riskless asset (topic 18).
  · There are `k` risky assets, numbered by `Fin k`, and one riskless asset that returns the rate
    `r` for sure. Asset `i` has expected return `μ i`. The spec takes the vector of expected
    excess returns `e = μ - r · 1` directly (`e i = μ i - r`).
  · A portfolio `w : Fin k → ℝ` holds `w i` dollars of risky asset `i`; the rest of the wealth sits
    in the riskless asset (borrowed when negative). Any `w i` may be negative (a short sale). No
    budget constraint, no transaction costs.
  · `S : Matrix (Fin k) (Fin k) ℝ` is the covariance matrix of the risky returns, assumed positive
    definite (`S.PosDef`: symmetric, and `x ⬝ᵥ (S *ᵥ x) > 0` for every `x ≠ 0`). The portfolio's
    expected excess return is `w ⬝ᵥ e` and its variance is `w ⬝ᵥ (S *ᵥ w)`.
  · `sharpe S e w` is the Sharpe ratio: expected excess return per unit of standard deviation.
  · `S⁻¹ *ᵥ e` is the maximum-Sharpe direction; this problem calls it the tangency portfolio.
    Rescaled to sum 1 (possible when `∑ i, (S⁻¹ *ᵥ e) i > 0`, the usual case) it is the textbook
    tangency portfolio, the fully invested risky portfolio where the capital market line touches
    the set of risky portfolios; a positive rescaling keeps the Sharpe ratio (part c). That Sharpe
    ratio `√(e ⬝ᵥ (S⁻¹ *ᵥ e))` is the slope of the capital market line.
  · All quantities are real numbers, never floats.
-/

-- BEGIN SPEC
/-- The Sharpe ratio of the portfolio `w`: its expected excess return `w ⬝ᵥ e` divided by its
standard deviation `√(w ⬝ᵥ (S *ᵥ w))`, where `S` is the covariance matrix. -/
noncomputable def sharpe {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (e w : Fin k → ℝ) : ℝ :=
  (w ⬝ᵥ e) / Real.sqrt (w ⬝ᵥ (S *ᵥ w))
-- END SPEC

/- SKELETON · mulVec_inv_mulVec   (replace `sorry` with `by`, then these steps)
  (milestone 1; used by milestone 3 and by sharpe_tangency. `S⁻¹ *ᵥ v` solves `S *ᵥ x = v`.)
  1. The determinant of `S` is a unit (nonzero):   hdet : IsUnit S.det                         R1
  2. Merge the two products into one:                                                         R2
     Checkpoint: the goal is then `(S * S⁻¹) *ᵥ v = v`.
  3. `S * S⁻¹ = 1`, using `hdet`:                                                             R3
     Checkpoint: the goal is then `1 *ᵥ v = v`.
  4. Finish:                                                                                  R4
-/
-- MILESTONE (optional: change or delete)
theorem mulVec_inv_mulVec {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (v : Fin k → ℝ) : S *ᵥ (S⁻¹ *ᵥ v) = v := by
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  rw [Matrix.mulVec_mulVec]
  rw [Matrix.mul_nonsing_inv S hdet]
  rw [Matrix.one_mulVec]

/- SKELETON · dot_mulVec_comm   (replace `sorry` with `by`, then these steps)
  (milestone 2; used by milestone 3. `S` is symmetric, so the two sides agree.)
  1. `S` equals its transpose:   hT : Sᵀ = S
     proof: R6 right to left, then R5:                                                    R6, R5
       Checkpoint: after R6 the goal is `Sᴴ = S`.
  2. R7 at `S` and `x` as a `have`:   h : x ᵥ* Sᵀ = S *ᵥ x
     then rewrite `hT` inside `h`:   h : x ᵥ* S = S *ᵥ x                                  R7, R8
  3. Goal: move `S` to the left factor, put `h` in, swap the two factors:          R9, rw [h], R10
     Checkpoint: after R9 the goal is `x ᵥ* S ⬝ᵥ y = y ⬝ᵥ S *ᵥ x`.
-/
-- MILESTONE (optional: change or delete)
theorem dot_mulVec_comm {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (x y : Fin k → ℝ) : x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
  have hT : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS.isHermitian.eq
  have h := Matrix.vecMul_transpose S x
  rw [hT] at h
  rw [Matrix.dotProduct_mulVec, h, dotProduct_comm]

/- SKELETON · cauchy_schwarz_S   (replace `sorry` with `by`, then these steps)
  (milestone 3, the heart of the proof; used by sharpe_le_tangency. Cauchy-Schwarz with `S`
  on one side and `S⁻¹` on the other, by completing the square.)
  1. Two facts about `S⁻¹ *ᵥ e`:
       hm : 0 < e ⬝ᵥ (S⁻¹ *ᵥ e)                                                         R11, R12
       h1 : S *ᵥ (S⁻¹ *ᵥ e) = e                                                       milestone 1
  2. From now on only `h1` matters about `S⁻¹ *ᵥ e`: replace it by a new vector `v` in `hm`, `h1`
     and the goal:                                                                           R13
     Checkpoint: the goal is then `(w ⬝ᵥ e) ^ 2 ≤ w ⬝ᵥ S *ᵥ w * e ⬝ᵥ v`.
     Checkpoint: leave `hm` out of the `at` list and step 7 fails, with
       `hm : 0 < e ⬝ᵥ S⁻¹ *ᵥ e` still in the context.
  3. The quadratic form of `S` is `≥ 0` at   z = (e ⬝ᵥ v) • w - (w ⬝ᵥ e) • v:
       h0 : 0 ≤ star z ⬝ᵥ S *ᵥ z     (as a `have` with `z` written out)                      R14
  4. In `h0`: drop the `star`, push `S *ᵥ` through `-` and `•` (two R17), then `rw [h1]`:
                                                                       R15, R16, R17, rw [h1]
     Checkpoint: `h0` is then
       `0 ≤ ((e ⬝ᵥ v) • w - (w ⬝ᵥ e) • v) ⬝ᵥ ((e ⬝ᵥ v) • S *ᵥ w - (w ⬝ᵥ e) • e)`.
  5. In `h0`: multiply out the dot product:                                                   R18
  6. In `h0`: `v ⬝ᵥ S *ᵥ w` becomes `w ⬝ᵥ e` (milestone 2 at `v` and `w`, then `h1`), and
     `v ⬝ᵥ e` becomes `e ⬝ᵥ v`:                                         milestone 2, rw [h1], R10
     Checkpoint: `h0` is then `0 ≤ e ⬝ᵥ v * (e ⬝ᵥ v * w ⬝ᵥ S *ᵥ w - w ⬝ᵥ e * w ⬝ᵥ e) -
       w ⬝ᵥ e * (e ⬝ᵥ v * w ⬝ᵥ e - w ⬝ᵥ e * e ⬝ᵥ v)`.
  7. `h0` says `0 ≤ m * (m * a - x ^ 2)` with `m > 0` (`hm`). Finish:                         R19
-/
-- MILESTONE (optional: change or delete)
theorem cauchy_schwarz_S {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (e : Fin k → ℝ) (he : e ≠ 0) (w : Fin k → ℝ) :
    (w ⬝ᵥ e) ^ 2 ≤ (w ⬝ᵥ (S *ᵥ w)) * (e ⬝ᵥ (S⁻¹ *ᵥ e)) := by
  have hm : 0 < e ⬝ᵥ (S⁻¹ *ᵥ e) := by simpa using hS.inv.dotProduct_mulVec_pos he
  have h1 : S *ᵥ (S⁻¹ *ᵥ e) = e := mulVec_inv_mulVec hS e
  -- WHY: after this, `S⁻¹` is gone; `nlinarith` needs `hm` to talk about the same `v`.
  generalize S⁻¹ *ᵥ e = v at hm h1 ⊢
  have h0 := hS.posSemidef.dotProduct_mulVec_nonneg ((e ⬝ᵥ v) • w - (w ⬝ᵥ e) • v)
  rw [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, h1] at h0
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h0
  rw [dot_mulVec_comm hS v w, h1, dotProduct_comm v e] at h0
  -- WHY: `h0` is `0 ≤ m * (m * a - x ^ 2)`; dividing by `m > 0` is a product with `hm`.
  nlinarith

/- SKELETON · div_sqrt_le_sqrt   (replace `sorry` with `by`, then these steps)
  (milestone 4; used by sharpe_le_tangency. Square roots: `x` may be negative.)
  1. Multiply the denominator across (it is positive by R20):                          R21, R20
     Checkpoint: the goal is then `x ≤ √b * √a`.
  2. Merge the two roots (with `ha.le`):                                                      R22
     Checkpoint: the goal is then `x ≤ √(b * a)`.
  3. Swap the factors to match `h`:                                                           R23
  4. `x ≤ |x| ≤ √(a * b)`: chain R24 and R25 (with `h`):                              R26, R24, R25
-/
-- MILESTONE (optional: change or delete)
theorem div_sqrt_le_sqrt {x a b : ℝ} (h : x ^ 2 ≤ a * b) (ha : 0 < a) :
    x / Real.sqrt a ≤ Real.sqrt b := by
  rw [div_le_iff₀ (Real.sqrt_pos.2 ha)]
  rw [← Real.sqrt_mul' b ha.le]
  rw [mul_comm b a]
  -- WHY: `x` may be negative, so `Real.le_sqrt` (which wants `0 ≤ x`) does not apply.
  exact le_trans (le_abs_self x) (Real.abs_le_sqrt h)

/- SKELETON · sharpe_le_tangency   (replace `sorry` with `by`, then these steps)
  Prove milestones 1–4 first; this proof uses milestones 3 and 4.
  1. The variance of `w` is positive:   ha : 0 < w ⬝ᵥ (S *ᵥ w)                                R12
  2. Unfold the Sharpe ratio:                                                                 R27
     Checkpoint: the goal is then `w ⬝ᵥ e / √(w ⬝ᵥ S *ᵥ w) ≤ √(e ⬝ᵥ S⁻¹ *ᵥ e)`.
  3. Milestone 4, fed with milestone 3 and `ha`:                                            exact
-/
-- BEGIN SPEC
theorem sharpe_le_tangency {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosDef)
    (e : Fin k → ℝ) (he : e ≠ 0) (w : Fin k → ℝ) (hw : w ≠ 0) :
    sharpe S e w ≤ Real.sqrt (e ⬝ᵥ (S⁻¹ *ᵥ e)) :=
-- END SPEC
  by
    have ha : 0 < w ⬝ᵥ (S *ᵥ w) := by simpa using hS.dotProduct_mulVec_pos hw
    unfold sharpe
    exact div_sqrt_le_sqrt (cauchy_schwarz_S hS e he w) ha

/- SKELETON · sharpe_tangency   (replace `sorry` with `by`, then these steps)
  Uses milestone 1.
  1. Unfold the Sharpe ratio:                                                                 R27
     Checkpoint: the goal is then
       `S⁻¹ *ᵥ e ⬝ᵥ e / √(S⁻¹ *ᵥ e ⬝ᵥ S *ᵥ S⁻¹ *ᵥ e) = √(e ⬝ᵥ S⁻¹ *ᵥ e)`.
  2. `rw` with milestone 1, then swap the factors of `S⁻¹ *ᵥ e ⬝ᵥ e`:                milestone 1, R10
     Checkpoint: the goal is then `e ⬝ᵥ S⁻¹ *ᵥ e / √(e ⬝ᵥ S⁻¹ *ᵥ e) = √(e ⬝ᵥ S⁻¹ *ᵥ e)`.
  3. `m / √m = √m`:                                                                           R28
-/
-- BEGIN SPEC
theorem sharpe_tangency {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosDef)
    (e : Fin k → ℝ) : sharpe S e (S⁻¹ *ᵥ e) = Real.sqrt (e ⬝ᵥ (S⁻¹ *ᵥ e)) :=
-- END SPEC
  by
    unfold sharpe
    rw [mulVec_inv_mulVec hS, dotProduct_comm (S⁻¹ *ᵥ e) e]
    exact Real.div_sqrt

/- SKELETON · sharpe_smul   (replace `sorry` with `by`, then these steps)
  No milestone needed, and no `S.PosDef`: this holds for every matrix.
  1. Unfold, push `S *ᵥ` through `c •`, then pull `c` out of the dot products:       R27, R17, R18
     Checkpoint: the goal is then
       `c * w ⬝ᵥ e / √(c * (c * w ⬝ᵥ S *ᵥ w)) = w ⬝ᵥ e / √(w ⬝ᵥ S *ᵥ w)`.
  2. Regroup to `c * c * _`, split the root, and `√(c * c) = c`:                R29, R30, R31, R32
     Checkpoint: the goal is then `c * w ⬝ᵥ e / (c * √(w ⬝ᵥ S *ᵥ w)) = w ⬝ᵥ e / √(w ⬝ᵥ S *ᵥ w)`.
  3. Cancel `c` (it is nonzero):                                                              R33
-/
-- BEGIN SPEC
theorem sharpe_smul {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (e w : Fin k → ℝ) (c : ℝ)
    (hc : 0 < c) : sharpe S e (c • w) = sharpe S e w :=
-- END SPEC
  by
    unfold sharpe
    rw [Matrix.mulVec_smul]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le]
    rw [mul_div_mul_left _ _ hc.ne']

end H168

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The bound is the Cauchy-Schwarz inequality `(w ⬝ᵥ e)² ≤ (w ⬝ᵥ S w) (e ⬝ᵥ S⁻¹ e)` followed
    by a square root. Prove it from `0 ≤ z ⬝ᵥ S z` for a well-chosen `z`, using only
    `S (S⁻¹ e) = e` and the symmetry of `S`. The tangency part is the same `S (S⁻¹ e) = e`.
H2. Milestone 1: `Matrix.mulVec_mulVec`, `Matrix.mul_nonsing_inv`, `Matrix.one_mulVec` (R2–R4).
    Milestone 2: `Matrix.dotProduct_mulVec`, `Matrix.vecMul_transpose`, `dotProduct_comm` (R5–R10).
    Milestone 3: `generalize S⁻¹ *ᵥ e = v at hm h1 ⊢` (R13), then
    `hS.posSemidef.dotProduct_mulVec_nonneg` (R14), multiply out (R15–R18), `nlinarith` (R19).
    Milestone 4: `div_le_iff₀`, `Real.sqrt_mul'`, `le_abs_self`, `Real.abs_le_sqrt` (R20–R26).
    Part (c): `Real.sqrt_mul`, `Real.sqrt_mul_self`, `mul_div_mul_left` (R29–R33).
H3. Milestone 3: `have h0 := hS.posSemidef.dotProduct_mulVec_nonneg ((e ⬝ᵥ v) • w - (w ⬝ᵥ e) • v)`,
    `rw [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, h1] at h0`,
    `simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h0`,
    `rw [dot_mulVec_comm hS v w, h1, dotProduct_comm v e] at h0`, then `nlinarith`.
    Milestone 4: `rw [div_le_iff₀ (Real.sqrt_pos.2 ha), ← Real.sqrt_mul' b ha.le, mul_comm b a]`,
    then `exact le_trans (le_abs_self x) (Real.abs_le_sqrt h)`.
-/
