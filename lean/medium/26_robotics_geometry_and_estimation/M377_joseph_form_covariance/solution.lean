/- M377 | Joseph-form covariance: always PSD, and the short form at the optimal gain | 15-20 min | Kalman filter, Matrix.PosSemidef, Matrix.PosDef, matrix inverse, noncommutative algebra, abel, mathlib
GOAL
  A robot tracks a state of `n` numbers and reads a sensor giving `m` numbers. `P` (n×n) is the covariance
  of the state estimate, `H` (m×n) the sensor matrix (a noiseless reading of state `x` is `H x`), `R` (m×m)
  the noise covariance, `K` (n×m) the gain: how strongly the estimate follows the reading.
  `joseph P H R K = (1 - K H) P (1 - K H)ᵀ + K R Kᵀ` is the covariance after the update. Filters often
  compute the short form `(1 - K H) P` instead. `S P H R = H P Hᵀ + R` is the covariance of the innovation
  (reading minus predicted reading), and `gainK P H R = P Hᵀ S⁻¹` is the Kalman gain.
  PSD (`PosSemidef`) means symmetric with `xᵀ M x ≥ 0` for all `x`; `PosDef` means `> 0` for `x ≠ 0`. Prove:
  (1) if `P` and `R` are PSD, the Joseph form is PSD for every gain `K`, even a wrong one;
  (2) if `P` is PSD and `R` is positive definite, then `S` is positive definite, hence invertible. `P` itself
      may be singular (some direction of the state is known exactly);
  (3) under the same hypotheses the Joseph form at the Kalman gain equals the short form.
  All entries are exact real numbers: no rounding. That `gainK` is the best gain is not proved here.

GUIDE
  Entries R1–R19: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace M377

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
/-- The Joseph form: the covariance after an update with an arbitrary gain `K`. -/
def joseph {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ
-- END SPEC

/- SKELETON · joseph_posSemidef
  1. Each summand is a PSD matrix between `B` and its transpose:               R1 (twice)
       h1 : ((1 - K * H) * P * (1 - K * H)ᴴ).PosSemidef       from `hP`, with `B` = `1 - K * H`
       h2 : (K * R * Kᴴ).PosSemidef                           from `hR`, with `B` = `K`
  2. The definition has `ᵀ`, the lemma gives `ᴴ`. Change both facts:           R2
  3. Unfold `joseph`:                                                          R3
  4. A sum of PSD matrices is PSD; `h1` and `h2` close the two goals:          R4
-/
-- BEGIN SPEC
theorem joseph_posSemidef {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosSemidef) (hR : R.PosSemidef)
    (K : Matrix (Fin n) (Fin m) ℝ) : (joseph P H R K).PosSemidef :=
-- END SPEC
  by
    have h1 := hP.mul_mul_conjTranspose_same (1 - K * H)
    have h2 := hR.mul_mul_conjTranspose_same K
    rw [conjTranspose_eq_transpose_of_trivial] at h1 h2
    rw [joseph]
    exact h1.add h2

/- SKELETON · S_posDef
  1. The first summand is PSD, as in `joseph_posSemidef`:                      R1 → R2
       h1 : (H * P * Hᵀ).PosSemidef                           from `hP`, with `B` = `H`
  2. Unfold `S`:                                                               R3
  3. PSD + positive definite is positive definite; `h1` and `hR` close the
     two goals:                                                                R5
-/
-- BEGIN SPEC
theorem S_posDef {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosSemidef) (hR : R.PosDef) : (S P H R).PosDef :=
-- END SPEC
  by
    have h1 := hP.mul_mul_conjTranspose_same H
    rw [conjTranspose_eq_transpose_of_trivial] at h1
    rw [S]
    -- WHY: `h1` is only PSD (`H * P * Hᵀ` can be singular). `R` makes the sum positive definite.
    exact PosDef.posSemidef_add h1 hR

/- SKELETON · joseph_gainK
  1. `S` can be inverted. Start from `S_posDef P H R hP hR`:                   R6 → R7
       hS : IsUnit (S P H R).det
  2. What the Kalman gain is for: multiplied by `S`, it loses the inverse.
       hK : gainK P H R * S P H R = P * Hᵀ         proof: R3 (`gainK`) → R8 → R9 → R10
  3. Unfold `S` inside `hK` and multiply out:                                  R3, R11 (both `at hK`)
       now hK : gainK P H R * (H * P * Hᵀ) + gainK P H R * R = P * Hᵀ
  4. Solve it for the noise term:
       hKR : gainK P H R * R = P * Hᵀ - gainK P H R * (H * P * Hᵀ)
                                                    proof: rw [← hK], R12
  5. In the goal: unfold `joseph`, substitute `hKR`, push `ᵀ` inwards:         R3, rw [hKR], R13 → R14 → R15
  6. Multiply everything out, every product grouped to the right:              R16, R17, R10, R18, R8
                                                                               (one `simp only`)
  7. The same products now stand on both sides, with signs that cancel:        R19
-/
-- BEGIN SPEC
theorem joseph_gainK {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosSemidef) (hR : R.PosDef) :
    joseph P H R (gainK P H R) = (1 - gainK P H R * H) * P :=
-- END SPEC
  by
    have hS := (S_posDef P H R hP hR).isUnit
    rw [isUnit_iff_isUnit_det] at hS
    have hK : gainK P H R * S P H R = P * Hᵀ := by
      rw [gainK, Matrix.mul_assoc, nonsing_inv_mul _ hS, Matrix.mul_one]
    rw [S, Matrix.mul_add] at hK
    have hKR : gainK P H R * R = P * Hᵀ - gainK P H R * (H * P * Hᵀ) := by
      rw [← hK, add_sub_cancel_left]
    rw [joseph, hKR, transpose_sub, transpose_one, transpose_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    abel

end M377

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) and (2): `B M Bᵀ` is PSD whenever `M` is (R1), and sums keep the property (R4, R5).
    (3): never expand `S⁻¹`. The only fact about the gain you need is `gainK * S = P Hᵀ`, which gives
    `gainK * R` (R9, R12). After that it is matrix algebra without `*`-commutativity.
H2. (1) `have h1 := hP.mul_mul_conjTranspose_same (1 - K * H)`, the same for `hR` and `K`, then
    `rw [conjTranspose_eq_transpose_of_trivial] at h1 h2`.
    (2) the same with `hP` and `H`, then `rw [S]`. Only `R` has to be positive definite (R5).
    (3) `hS` is `(S_posDef P H R hP hR).isUnit`, rewritten with `isUnit_iff_isUnit_det`. Then
    `rw [gainK, Matrix.mul_assoc, nonsing_inv_mul _ hS, Matrix.mul_one]` proves `hK`.
H3. (1) ends with `exact h1.add h2`, (2) with `exact PosDef.posSemidef_add h1 hR`.
    (3) `rw [S, Matrix.mul_add] at hK`, get `hKR` by `rw [← hK, add_sub_cancel_left]`, then
    `rw [joseph, hKR, transpose_sub, transpose_one, transpose_mul]`, then
    `simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]`, `abel`.
-/
