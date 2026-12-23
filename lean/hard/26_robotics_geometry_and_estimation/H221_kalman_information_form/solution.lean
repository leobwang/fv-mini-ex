/- H221 | The information form of the Kalman update equals the covariance form | 1-1.5 h | Kalman filter, information filter, Woodbury identity, Matrix.PosDef, matrix inverse, noncommutative algebra, abel, mathlib
GOAL
  A robot tracks a state of `n` numbers and reads a sensor giving `m` numbers. `P` (n×n) is the covariance
  of the state estimate before the reading, `H` (m×n) the sensor matrix (a noiseless reading of state `x` is
  `H x`), `R` (m×m) the noise covariance. `S P H R = H P Hᵀ + R` is the covariance of the innovation (reading
  minus predicted reading), `gainK P H R = P Hᵀ S⁻¹` the Kalman gain, and `postCov P H R = (1 - gainK H) P` the
  covariance after the reading. This is the covariance form: it inverts the m×m matrix `S`.
  The information form tracks the inverse covariance `P⁻¹`, the information, and a reading adds `Hᵀ R⁻¹ H` to it.
  `PosDef` means symmetric with `xᵀ M x > 0` for all `x ≠ 0`. For positive definite `P` and `R`, prove:
  (1) both forms agree: `(P⁻¹ + Hᵀ R⁻¹ H)⁻¹ = postCov P H R`;
  (2) the gain can be read off the new covariance: `gainK P H R = postCov P H R * Hᵀ * R⁻¹`;
  (3) the new covariance is positive definite again, so the next update can start from it.
  All entries are exact real numbers: no rounding. The update of the estimate itself, and why this gain is the
  best one, are left out. Mathlib's Woodbury lemmas state (1) in another form, so they are banned.
BANNED: Matrix.add_mul_mul_inv_eq_sub, Matrix.add_mul_mul_inv_eq_sub', Matrix.invOf_add_mul_mul, Matrix.invOf_add_mul_mul', Matrix.add_mul_mul_invOf_mul_eq_one, Matrix.add_mul_mul_invOf_mul_eq_one', Matrix.add_mul_mul_mul_invOf_eq_one, Matrix.add_mul_mul_mul_invOf_eq_one', Matrix.invertibleAddMulMul, Matrix.invertibleAddMulMul'

GUIDE
  Entries R1–R28: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace H221

-- BEGIN SPEC
/-- Innovation covariance: the uncertainty of the reading minus the predicted reading. -/
def S {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  H * P * Hᵀ + R

/-- The Kalman gain. -/
noncomputable def gainK {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  P * Hᵀ * (S P H R)⁻¹
-- END SPEC

-- BEGIN SPEC
/-- The covariance after the reading, in the covariance form. -/
noncomputable def postCov {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - gainK P H R * H) * P
-- END SPEC

/- SKELETON · isUnit_det_S   (milestone 1; milestone 3 and the second theorem use it)
  1. `H P Hᵀ` is positive semidefinite (`xᵀ M x ≥ 0`, short: PSD):              R1 → R2 → R3
       h1 : (H * P * Hᵀ).PosSemidef
     R3 only makes `h1` readable: step 2 also accepts it with `Hᴴ`.
  2. Positive definite + PSD is positive definite, in that order:               R4 → R5 → R6
       hS : (S P H R).PosDef
  3. So `S` is invertible, and so is its determinant:                           R7 → R8
-/
-- MILESTONE (optional: change or delete)
-- the innovation covariance can be inverted
theorem isUnit_det_S {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef) (hR : R.PosDef) : IsUnit (S P H R).det := by
  have h1 := hP.posSemidef.mul_mul_conjTranspose_same H
  rw [conjTranspose_eq_transpose_of_trivial] at h1
  have hS : (S P H R).PosDef := by
    rw [S, add_comm]
    exact hR.add_posSemidef h1
  have hSu := hS.isUnit
  rw [isUnit_iff_isUnit_det] at hSu
  exact hSu

/- SKELETON · inv_mul_gainK   (milestone 2; milestone 4 uses it)
  1. hPu : IsUnit P.det                                                         R7 → R8
  2. Unfold `gainK` and group to the right, so that `P⁻¹` meets `P`:            R4 → R9
       ⊢ P⁻¹ * (P * (Hᵀ * (S P H R)⁻¹)) = Hᵀ * (S P H R)⁻¹
  3. Cancel:                                                                    R10
-/
-- MILESTONE (optional: change or delete)
-- the information matrix cancels the covariance inside the gain
theorem inv_mul_gainK {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef) :
    P⁻¹ * gainK P H R = Hᵀ * (S P H R)⁻¹ := by
  have hPu := hP.isUnit
  rw [isUnit_iff_isUnit_det] at hPu
  rw [gainK, Matrix.mul_assoc]
  rw [nonsing_inv_mul_cancel_left _ _ hPu]

/- SKELETON · bracket_eq_zero   (milestone 3; uses milestone 1, milestone 4 uses it)
  1. hSu : IsUnit (S P H R).det    milestone 1;    hRu : IsUnit R.det           R7 → R8
  2. The definition of `S`, solved for its first summand:
       h1 : H * P * Hᵀ = S P H R - R                                            R4 → R11
  3. Substitute it and multiply out:                                            rw [h1], R12 → R13
       ⊢ R⁻¹ - (S P H R)⁻¹ - (R⁻¹ * S P H R * (S P H R)⁻¹ - R⁻¹ * R * (S P H R)⁻¹) = 0
  4. Cancel `R⁻¹ * R`, then (after regrouping) `S * S⁻¹`:                       R14 → R16, R9 → R15 → R17
       ⊢ R⁻¹ - (S P H R)⁻¹ - (R⁻¹ - (S P H R)⁻¹) = 0
  5. Cancel the summands:                                                       R18
-/
-- MILESTONE (optional: change or delete)
-- everything that will stand between `Hᵀ` and `H` in milestone 4
theorem bracket_eq_zero {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef) (hR : R.PosDef) :
    R⁻¹ - (S P H R)⁻¹ - R⁻¹ * (H * P * Hᵀ) * (S P H R)⁻¹ = 0 := by
  have hSu := isUnit_det_S P H R hP hR
  have hRu := hR.isUnit
  rw [isUnit_iff_isUnit_det] at hRu
  -- WHY: rewriting `H P Hᵀ` as `S - R` lets both inverses cancel; unfolding `S` would block that.
  have h1 : H * P * Hᵀ = S P H R - R := by
    rw [S, add_sub_cancel_right]
  rw [h1, Matrix.mul_sub, Matrix.sub_mul]
  rw [nonsing_inv_mul _ hRu, Matrix.one_mul]
  rw [Matrix.mul_assoc, mul_nonsing_inv _ hSu, Matrix.mul_one]
  abel

/- SKELETON · info_mul_postCov   (milestone 4; uses milestones 2 and 3)
  1. hPu : IsUnit P.det                                                         R7 → R8
  2. Collect all terms except `P⁻¹` between `Hᵀ` and `H`:
       h2 : (P⁻¹ + Hᵀ * R⁻¹ * H) * (1 - gainK P H R * H)
              = P⁻¹ + Hᵀ * (R⁻¹ - (S P H R)⁻¹ - R⁻¹ * (H * P * Hᵀ) * (S P H R)⁻¹) * H
       proof: multiply out the left side only                                   R12 → R17 → R19
         bring `P⁻¹` next to `gainK P H R`, use milestone 2, unfold the other gain:
                                                                                R20, rw [inv_mul_gainK P H R hP], R4
           ⊢ P⁻¹ + Hᵀ * R⁻¹ * H - (Hᵀ * (S P H R)⁻¹ * H + Hᵀ * R⁻¹ * H * (P * Hᵀ * (S P H R)⁻¹ * H)) =
               P⁻¹ + Hᵀ * (R⁻¹ - (S P H R)⁻¹ - R⁻¹ * (H * P * Hᵀ) * (S P H R)⁻¹) * H
         multiply out both sides, every product grouped to the right:           R12, R13, R9 (one `simp only`)
         the same products stand on both sides:                                 R18
  3. h1 : (P⁻¹ + Hᵀ * R⁻¹ * H) * (1 - gainK P H R * H) = P⁻¹
       proof: use `h2`; the bracket is 0 by milestone 3; remove the zeros:      rw [h2, …], R21 → R22 → R23
  4. Unfold `postCov`, regroup to the left so that `h1` applies, cancel `P`:    R4 → R20, rw [h1], R14
-/
-- MILESTONE (optional: change or delete)
-- the information matrix times the new covariance is the identity
theorem info_mul_postCov {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef) (hR : R.PosDef) :
    (P⁻¹ + Hᵀ * R⁻¹ * H) * postCov P H R = 1 := by
  have hPu := hP.isUnit
  rw [isUnit_iff_isUnit_det] at hPu
  have h2 : (P⁻¹ + Hᵀ * R⁻¹ * H) * (1 - gainK P H R * H)
      = P⁻¹ + Hᵀ * (R⁻¹ - (S P H R)⁻¹ - R⁻¹ * (H * P * Hᵀ) * (S P H R)⁻¹) * H := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul]
    rw [← Matrix.mul_assoc P⁻¹, inv_mul_gainK P H R hP, gainK]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have h1 : (P⁻¹ + Hᵀ * R⁻¹ * H) * (1 - gainK P H R * H) = P⁻¹ := by
    rw [h2, bracket_eq_zero P H R hP hR, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [postCov, ← Matrix.mul_assoc, h1, nonsing_inv_mul _ hPu]

/- SKELETON · info_inv_eq_postCov
  1. A matrix that gives 1 when multiplied on the right is the inverse:         R24
       ⊢ (P⁻¹ + Hᵀ * R⁻¹ * H) * postCov P H R = 1
  2. That is milestone 4.
-/
-- BEGIN SPEC
theorem info_inv_eq_postCov {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef) (hR : R.PosDef) :
    (P⁻¹ + Hᵀ * R⁻¹ * H)⁻¹ = postCov P H R :=
-- END SPEC
  by
    apply inv_eq_right_inv
    exact info_mul_postCov P H R hP hR

/- SKELETON · gainK_eq
  Uses milestone 1 only.
  1. hSu : IsUnit (S P H R).det    milestone 1;    hRu : IsUnit R.det           R7 → R8
  2. What the gain is for: multiplied by `S`, it loses the inverse.
       hK : gainK P H R * S P H R = P * Hᵀ                                      R4 (`gainK`) → R9 → R14 → R17
     Unfold `S` inside `hK` and multiply out:                                   R4, R25 (both `at hK`)
       now hK : gainK P H R * (H * P * Hᵀ) + gainK P H R * R = P * Hᵀ
  3. h1 : postCov P H R * Hᵀ = gainK P H R * R
       proof: unfold `postCov`, multiply out, put `hK` in place of `P * Hᵀ`:    R4 → R13 → R16 → R13, rw [← hK]
           ⊢ gainK P H R * (H * P * Hᵀ) + gainK P H R * R - gainK P H R * H * P * Hᵀ = gainK P H R * R
         group every product to the right, then cancel:                         R9 (`simp only`), R26
  4. In the goal: substitute `h1`, then cancel `R * R⁻¹`:                       rw [h1], R9 → R15 → R17
-/
-- BEGIN SPEC
theorem gainK_eq {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef) (hR : R.PosDef) :
    gainK P H R = postCov P H R * Hᵀ * R⁻¹ :=
-- END SPEC
  by
    have hSu := isUnit_det_S P H R hP hR
    have hRu := hR.isUnit
    rw [isUnit_iff_isUnit_det] at hRu
    have hK : gainK P H R * S P H R = P * Hᵀ := by
      rw [gainK, Matrix.mul_assoc, nonsing_inv_mul _ hSu, Matrix.mul_one]
    rw [S, Matrix.mul_add] at hK
    have h1 : postCov P H R * Hᵀ = gainK P H R * R := by
      rw [postCov, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, ← hK]
      simp only [Matrix.mul_assoc]
      rw [add_sub_cancel_left]
    rw [h1, Matrix.mul_assoc, mul_nonsing_inv _ hRu, Matrix.mul_one]

/- SKELETON · postCov_posDef
  Uses the first theorem: show that the information matrix is positive definite, then invert it.
  1. The information of the reading is PSD, because `R⁻¹` is positive definite: R27 → R1 → R2 (with `B` = `Hᵀ`)
       h1 : (Hᵀ * R⁻¹ * Hᵀᴴ).PosSemidef
     Optional, to make `h1` readable (step 3 also accepts it as it is):         R3 → R28
       now h1 : (Hᵀ * R⁻¹ * H).PosSemidef
  2. Replace `postCov` by the inverse of the information matrix:                rw [← info_inv_eq_postCov P H R hP hR]
       ⊢ (P⁻¹ + Hᵀ * R⁻¹ * H)⁻¹.PosDef
  3. The sum is positive definite, hence so is its inverse:                     R27 (for `P`) → R6 → R27
-/
-- BEGIN SPEC
theorem postCov_posDef {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef) (hR : R.PosDef) : (postCov P H R).PosDef :=
-- END SPEC
  by
    have h1 := hR.inv.posSemidef.mul_mul_conjTranspose_same Hᵀ
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h1
    rw [← info_inv_eq_postCov P H R hP hR]
    exact (hP.inv.add_posSemidef h1).inv

end H221

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Never compute an inverse. (1) To show `A⁻¹ = B` it is enough that `A * B = 1` (R24), so multiply out
    (information) * (new covariance) and watch everything except 1 cancel. (2) The only fact about the gain you
    need is `gainK * S = P Hᵀ`. (3) An inverse of a positive definite matrix is positive definite (R27), and by (1)
    `postCov` is such an inverse.
H2. Milestone 1 (R1–R8): `H P Hᵀ` is PSD, `R` is positive definite, so is the sum. Milestone 2: group to the
    right (R9), then R10. Milestone 3: replace `H P Hᵀ` by `S - R`; then `R⁻¹ (S - R) S⁻¹ = R⁻¹ - S⁻¹`. Milestone 4:
    `P⁻¹` times the gain is `Hᵀ S⁻¹` (milestone 2), so all other terms have the shape `Hᵀ … H`, and what stands in
    the middle is the bracket of milestone 3. Theorem 2: `postCov * Hᵀ = P Hᵀ - gainK (H P Hᵀ) = gainK * R`.
H3. Milestone 3: `rw [h1, Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hRu, Matrix.one_mul, Matrix.mul_assoc,`
      `mul_nonsing_inv _ hSu, Matrix.mul_one]`, then `abel`.
    Milestone 4, `h2`: `rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, ← Matrix.mul_assoc P⁻¹,`
      `inv_mul_gainK P H R hP, gainK]`, then `simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]`, `abel`.
    (1) is `exact inv_eq_right_inv (info_mul_postCov P H R hP hR)`.
    (2) `h1`: `rw [postCov, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, ← hK]`, then
      `simp only [Matrix.mul_assoc]` and `rw [add_sub_cancel_left]`.
    (3) starts with `have h1 := hR.inv.posSemidef.mul_mul_conjTranspose_same Hᵀ` and ends with
      `exact (hP.inv.add_posSemidef h1).inv`.
-/
