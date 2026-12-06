/- H167 | The global minimum-variance portfolio | 30-60 min | mean-variance, minimum-variance portfolio, covariance matrix, Matrix.PosDef, PosDef.inv, nonsingular inverse, dotProduct, mulVec, vecMul, transpose, symmetric bilinear form, orthogonal decomposition, by_contra, linarith, mathlib
GOAL
  `k ≥ 1` assets have a covariance matrix `S` (a `k × k` real matrix, positive definite). A
  portfolio `w : Fin k → ℝ` is fully invested when `∑ i, w i = 1`; its variance is
  `w ⬝ᵥ (S *ᵥ w)` (`⬝ᵥ` dot product, `*ᵥ` matrix times vector). Write `1` for the all-ones vector,
  `S⁻¹` for the inverse matrix, `c = 1 ⬝ᵥ (S⁻¹ *ᵥ 1)`, and `wStar S = c⁻¹ • (S⁻¹ *ᵥ 1)`. Prove:
  (a) `wStar S` is fully invested; (b) its variance is `c⁻¹`; (c) every fully invested `w` has
  variance at least that; (d) a fully invested `w` with the same variance is `wStar S`.

GUIDE
  Entries R1–R28: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H167

open Matrix

/- MODEL: mean-variance with a covariance matrix (topic 18).
  · There are `k` assets, numbered by `Fin k`, and `[NeZero k]` says `k ≥ 1`. Returns are real
    numbers, never floats.
  · `S i j` is the covariance of the returns of assets `i` and `j` (`S i i` is the variance of
    asset `i`). The hypothesis `S.PosDef` says `S` is symmetric and every portfolio `w ≠ 0` has
    variance `w ⬝ᵥ (S *ᵥ w) > 0`: no combination of the assets is riskless.
  · A portfolio `w : Fin k → ℝ` puts the fraction `w i` of wealth in asset `i`. It is fully
    invested (the budget constraint) when `∑ i, w i = 1`. Weights may be negative (short sales).
    No transaction costs, no position limits.
  · The variance of the portfolio's return is `w ⬝ᵥ (S *ᵥ w) = ∑ i, ∑ j, w i * S i j * w j`.
  · `wStar S` is the global minimum-variance portfolio: `S⁻¹ *ᵥ 1` rescaled so that its weights
    add up to 1. Expected returns play no part.
-/

-- BEGIN SPEC
/-- The global minimum-variance portfolio: `S⁻¹ *ᵥ 1`, divided by `1 ⬝ᵥ (S⁻¹ *ᵥ 1)` (the sum of
its weights). -/
noncomputable def wStar {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) : Fin k → ℝ :=
  (1 ⬝ᵥ (S⁻¹ *ᵥ 1))⁻¹ • (S⁻¹ *ᵥ 1)
-- END SPEC

/- SKELETON · one_dot_inv_one_pos   (milestone 1; replace `sorry` with `by`, then these steps)
  `S⁻¹` is positive definite too, and `1 ⬝ᵥ (S⁻¹ *ᵥ 1)` is its "variance" at the vector `1`.
  1. The all-ones vector is not the zero vector (this uses `[NeZero k]`):
       h1 : (1 : Fin k → ℝ) ≠ 0                                                            R1
  2. Positivity of `S⁻¹` at `1`, as a `have`:                                         R2 → R3
       Checkpoint: the context then has `h : 0 < star 1 ⬝ᵥ S⁻¹ *ᵥ 1`.
  3. Remove the `star` from `h`, then `exact h`:                                            R4
     (`exact h` alone also works: over ℝ, `star 1` unfolds to `1`. `linarith` in the last two
     theorems does not see through `star`, so learn R4 here.)
-/
-- MILESTONE (optional: change or delete)
-- The normaliser `c = 1 ⬝ᵥ (S⁻¹ *ᵥ 1)` is positive, so `c⁻¹` in `wStar` is a real division.
theorem one_dot_inv_one_pos {k : ℕ} [NeZero k] (S : Matrix (Fin k) (Fin k) ℝ)
    (hS : S.PosDef) : 0 < 1 ⬝ᵥ (S⁻¹ *ᵥ 1) :=
  by
    have h1 : (1 : Fin k → ℝ) ≠ 0 := one_ne_zero
    have h := hS.inv.dotProduct_mulVec_pos h1
    -- WHY: the lemma is stated with `star x`. Over ℝ `star` is the identity: `exact` sees that,
    -- `linarith` does not, so remove it.
    rw [star_trivial] at h
    exact h

/- SKELETON · mulVec_wStar   (milestone 2; replace `sorry` with `by`, then these steps)
  The first-order condition: `S` sends the optimal portfolio to a constant vector.
  1. `S` is invertible, as a `have`:                                                        R5
       hdet : IsUnit S.det
  2. Unfold `wStar`:                                                                        R6
       Checkpoint: the goal is then
         `S *ᵥ (1 ⬝ᵥ S⁻¹ *ᵥ 1)⁻¹ • S⁻¹ *ᵥ 1 = (1 ⬝ᵥ S⁻¹ *ᵥ 1)⁻¹ • 1`.
  3. Pull the scalar out, merge `S *ᵥ (S⁻¹ *ᵥ 1)` into `(S * S⁻¹) *ᵥ 1`, cancel `S * S⁻¹`
     with `hdet`, then `1 *ᵥ v = v`:                                          R7 → R8 → R9 → R10
       Checkpoint: before R10 the goal is `(1 ⬝ᵥ S⁻¹ *ᵥ 1)⁻¹ • 1 *ᵥ 1 = (1 ⬝ᵥ S⁻¹ *ᵥ 1)⁻¹ • 1`.
-/
-- MILESTONE (optional: change or delete)
-- `S *ᵥ wStar S` has the same entry `c⁻¹` in every position.
theorem mulVec_wStar {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosDef) :
    S *ᵥ wStar S = (1 ⬝ᵥ (S⁻¹ *ᵥ 1))⁻¹ • 1 :=
  by
    have hdet : IsUnit S.det := (isUnit_iff_isUnit_det S).1 hS.isUnit
    unfold wStar
    rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv S hdet, one_mulVec]

/- SKELETON · wStar_budget   (replace `sorry` with `by`, then these steps)
  1. Write the sum as a dot product with `1` (R11 right to left):                         R11
       Checkpoint: the goal is then `1 ⬝ᵥ wStar S = 1`.
  2. Unfold `wStar`, pull the scalar out of the dot product, `•` → `*`:       R6 → R12 → R13
       Checkpoint: the goal is then `(1 ⬝ᵥ S⁻¹ *ᵥ 1)⁻¹ * 1 ⬝ᵥ S⁻¹ *ᵥ 1 = 1`.
  3. `c⁻¹ * c = 1`; its `c ≠ 0` comes from milestone 1:                              R14, R15
-/
-- BEGIN SPEC
theorem wStar_budget {k : ℕ} [NeZero k] (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosDef) :
    ∑ i, wStar S i = 1 :=
-- END SPEC
  by
    rw [← one_dotProduct]
    unfold wStar
    rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (one_dot_inv_one_pos S hS).ne']

/- SKELETON · wStar_variance   (replace `sorry` with `by`, then these steps)
  1. `rw` with milestone 2 (it rewrites `S *ᵥ wStar S`), pull the scalar out, and turn
     `v ⬝ᵥ 1` into a sum:                                                  milestone 2, R12, R16
       Checkpoint: the goal is then `(1 ⬝ᵥ S⁻¹ *ᵥ 1)⁻¹ • ∑ i, wStar S i = (1 ⬝ᵥ S⁻¹ *ᵥ 1)⁻¹`.
  2. `rw [wStar_budget S hS]`, then `•` → `*` and `x * 1 = x`:                         R13, R17
-/
-- BEGIN SPEC
theorem wStar_variance {k : ℕ} [NeZero k] (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosDef) :
    wStar S ⬝ᵥ (S *ᵥ wStar S) = (1 ⬝ᵥ (S⁻¹ *ᵥ 1))⁻¹ :=
-- END SPEC
  by
    rw [mulVec_wStar S hS, dotProduct_smul, dotProduct_one, wStar_budget S hS, smul_eq_mul,
      mul_one]

/- SKELETON · dot_mulVec_symm   (milestone 3; replace `sorry` with `by`, then these steps)
  1. `S` equals its transpose, as a `have` (`Sᴴ` is the conjugate transpose):
       hT : Sᵀ = S         proof: R18 right to left, then R19                          R18, R19
       Checkpoint: after R18 the goal is `Sᴴ = S`.
  2. Move `S` to the left vector, swap the two sides of the dot product:              R20, R21
       Checkpoint: the goal is then `y ⬝ᵥ x ᵥ* S = y ⬝ᵥ S *ᵥ x`.
  3. Write `S *ᵥ x` as `x ᵥ* Sᵀ` (R22 right to left), then `rw [hT]`:                R22, rw [hT]
-/
-- MILESTONE (optional: change or delete)
-- A covariance matrix is symmetric, so `x ⬝ᵥ (S *ᵥ y)` (a covariance of two portfolios) is
-- symmetric in `x` and `y`.
theorem dot_mulVec_symm {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosDef)
    (x y : Fin k → ℝ) : x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) :=
  by
    have hT : Sᵀ = S := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hS.isHermitian.eq
    rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, hT]

/- SKELETON · variance_split   (milestone 4; replace `sorry` with `by`, then these steps)
  Write `δ = w - wStar S` (it sums to 0). The cross term `δ ⬝ᵥ (S *ᵥ wStar S)` vanishes.
  1. Expand the last term into four dot products:                                     R23, R24
       Checkpoint: the goal is then `w ⬝ᵥ S *ᵥ w = wStar S ⬝ᵥ S *ᵥ wStar S +
         (w ⬝ᵥ S *ᵥ w - wStar S ⬝ᵥ S *ᵥ w - (w ⬝ᵥ S *ᵥ wStar S - wStar S ⬝ᵥ S *ᵥ wStar S))`.
  2. Turn `wStar S ⬝ᵥ S *ᵥ w` into `w ⬝ᵥ S *ᵥ wStar S`:                         milestone 3
  3. Replace every `S *ᵥ wStar S` (milestone 2), pull the scalars out (R12), turn each
     `v ⬝ᵥ 1` into a sum (R16), then `rw [hw, wStar_budget S hS]`:   milestone 2, R12, R16
       Checkpoint: the goal is then `w ⬝ᵥ S *ᵥ w = (1 ⬝ᵥ S⁻¹ *ᵥ 1)⁻¹ • 1 +
         (w ⬝ᵥ S *ᵥ w - (1 ⬝ᵥ S⁻¹ *ᵥ 1)⁻¹ • 1 - ((1 ⬝ᵥ S⁻¹ *ᵥ 1)⁻¹ • 1 - (1 ⬝ᵥ S⁻¹ *ᵥ 1)⁻¹ • 1))`.
  4. ring
       Checkpoint: without step 2, `ring` fails; `ring_nf` leaves
         `w ⬝ᵥ S *ᵥ w = (1 ⬝ᵥ S⁻¹ *ᵥ 1)⁻¹ + w ⬝ᵥ S *ᵥ w - wStar S ⬝ᵥ S *ᵥ w`.
-/
-- MILESTONE (optional: change or delete)
-- Every fully invested portfolio's variance is the minimum plus the variance of the difference.
theorem variance_split {k : ℕ} [NeZero k] (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosDef)
    (w : Fin k → ℝ) (hw : ∑ i, w i = 1) :
    w ⬝ᵥ (S *ᵥ w) = wStar S ⬝ᵥ (S *ᵥ wStar S) + (w - wStar S) ⬝ᵥ (S *ᵥ (w - wStar S)) :=
  by
    rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      dot_mulVec_symm S hS (wStar S) w]
    -- WHY: symmetry first; afterwards every `S *ᵥ wStar S` can be replaced by `c⁻¹ • 1`.
    rw [mulVec_wStar S hS, dotProduct_smul, dotProduct_smul, dotProduct_one, dotProduct_one, hw,
      wStar_budget S hS]
    ring

/- SKELETON · wStar_min_variance   (replace `sorry` with `by`, then these steps)
  1. The difference `w - wStar S` has variance `≥ 0`, as a `have`; remove its `star`:   R25, R4
       Checkpoint: the context then has `h : 0 ≤ (w - wStar S) ⬝ᵥ S *ᵥ (w - wStar S)`.
  2. `rw` with milestone 4:                                                      milestone 4
       Checkpoint: the goal is then `wStar S ⬝ᵥ S *ᵥ wStar S ≤
         wStar S ⬝ᵥ S *ᵥ wStar S + (w - wStar S) ⬝ᵥ S *ᵥ (w - wStar S)`.
  3. Finish from `h`:                                                                      R26
       Checkpoint: without the R4 step, `linarith` fails: `h` still reads
         `0 ≤ star (w - wStar S) ⬝ᵥ S *ᵥ (w - wStar S)`.
-/
-- BEGIN SPEC
theorem wStar_min_variance {k : ℕ} [NeZero k] (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosDef)
    (w : Fin k → ℝ) (hw : ∑ i, w i = 1) :
    wStar S ⬝ᵥ (S *ᵥ wStar S) ≤ w ⬝ᵥ (S *ᵥ w) :=
-- END SPEC
  by
    have h := hS.posSemidef.dotProduct_mulVec_nonneg (w - wStar S)
    rw [star_trivial] at h
    rw [variance_split S hS w hw]
    linarith

/- SKELETON · wStar_unique   (replace `sorry` with `by`, then these steps)
  1. `rw` with milestone 4 at `h`:                                               milestone 4
       Checkpoint: then `h : wStar S ⬝ᵥ S *ᵥ wStar S + (w - wStar S) ⬝ᵥ S *ᵥ (w - wStar S) =
         wStar S ⬝ᵥ S *ᵥ wStar S`.
  2. Assume `w ≠ wStar S` (named `hne`):                                                   R27
       Checkpoint: the goal is then `False`, with `hne : ¬w = wStar S`.
  3. Then `w - wStar S ≠ 0`, so its variance is `> 0`, as a `have hpos`; remove the
     `star`:                                                                      R28, R3, R4
  4. Finish from `h` and `hpos`:                                                           R26
-/
-- BEGIN SPEC
theorem wStar_unique {k : ℕ} [NeZero k] (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosDef)
    (w : Fin k → ℝ) (hw : ∑ i, w i = 1) (h : w ⬝ᵥ (S *ᵥ w) = wStar S ⬝ᵥ (S *ᵥ wStar S)) :
    w = wStar S :=
-- END SPEC
  by
    rw [variance_split S hS w hw] at h
    by_contra hne
    have hpos := hS.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
    rw [star_trivial] at hpos
    linarith

end H167

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything follows from one fact: `S *ᵥ wStar S` is the constant vector `c⁻¹ • 1`
    (milestone 2). So for any `δ` that sums to 0, `δ ⬝ᵥ (S *ᵥ wStar S) = c⁻¹ * ∑ δ = 0`, and
    the variance of `wStar S + δ` is the variance of `wStar S` plus the variance of `δ`
    (milestone 4, which needs the symmetry of milestone 3). Positive definiteness does the rest.
H2. Milestone 1: `hS.inv.dotProduct_mulVec_pos h1` (R2, R3), then `star_trivial` (R4).
    Milestone 2: `isUnit_iff_isUnit_det` (R5), `mulVec_smul`, `mulVec_mulVec`, `mul_nonsing_inv`,
    `one_mulVec` (R7–R10). (a) `wStar_budget`: `← one_dotProduct`, `dotProduct_smul`,
    `smul_eq_mul`, `inv_mul_cancel₀` (R11–R15). (b) `wStar_variance`: milestone 2, then
    `dotProduct_smul`, `dotProduct_one`, (a), `smul_eq_mul`, `mul_one` (R12, R16, R13, R17).
    Milestone 3: `conjTranspose_eq_transpose_of_trivial`, `hS.isHermitian.eq`, `dotProduct_mulVec`,
    `dotProduct_comm`, `vecMul_transpose` (R18–R22). Milestone 4: `mulVec_sub`, `dotProduct_sub`,
    `sub_dotProduct` (R23, R24), then the (b) rewrites with `hw`, and `ring`.
    (c) `wStar_min_variance`: `posSemidef` (R25), `star_trivial` (R4), `linarith` (R26).
    (d) `wStar_unique`: `by_contra`, `sub_ne_zero`, `dotProduct_mulVec_pos` (R27, R28, R3), R4, R26.
H3. Milestone 2: `rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv S hdet, one_mulVec]`.
    Milestone 3: `rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, hT]`.
    Milestone 4: `rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    dot_mulVec_symm S hS (wStar S) w]`, then `rw [mulVec_wStar S hS, dotProduct_smul,
    dotProduct_smul, dotProduct_one, dotProduct_one, hw, wStar_budget S hS]` and `ring`.
    (d): `have hpos := hS.dotProduct_mulVec_pos (sub_ne_zero.2 hne)`.
-/
