/- M381 | Orthogonal maps scale cross products by their determinant | 15-20 min | cross product, orthogonalGroup, specialOrthogonalGroup, adjugate, determinant, mulVec, mathlib
GOAL
  `a ⨯₃ b` is the cross product of two vectors in 3-D. An orthogonal matrix `R` (`R * Rᵀ = 1`, i.e.
  `R ∈ O(3)`) is a rotation if `det R = 1` and a rotation combined with a reflection if `det R = -1`.
  Prove `R (a ⨯₃ b) = det R • (Ra ⨯₃ Rb)` for every orthogonal `R`, hence `R (a ⨯₃ b) = Ra ⨯₃ Rb`
  for a rotation (`R ∈ SO(3)`). So a robot may compute the velocity `v = ω ⨯₃ r` of a point (`ω` the
  angular velocity, `r` the position) or a torque `τ = r ⨯₃ F` (`F` a force) in any rotated frame.
  Then prove that the mirror `D = diag(1, 1, -1)` is orthogonal and does not commute with `⨯₃`.
  Excluded: motion in time, translations, matrices that are not orthogonal.

GUIDE
  Entries R1–R27: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace M381

/- SKELETON · orthogonal_mulVec_cross
  1. For ANY matrix, mapping both factors applies the transposed adjugate:     R1
       hc : (R *ᵥ a) ⨯₃ (R *ᵥ b) = R.adjugateᵀ *ᵥ (a ⨯₃ b)
       proof: three coordinate goals                                          R2, R3
              write out both sides (one `simp` with five names)               R4, R5, R6
              three polynomial equations are left; close each                 R7
  2. Turn the membership `hR` into the equation `R * Rᵀ = 1`:                   R8
  3. For an orthogonal matrix the adjugate is the transpose, up to det:        R1
       hA : R.adjugate = R.det • Rᵀ
       proof: put a `1` on the right of the adjugate, write it as `R * Rᵀ`     R9, rw [← hR]
              regroup, so that `adjugate R * R` appears; replace it            R10 → R11
              take the scalar out, drop the `1`                               R12 → R13
  4. The determinant squares to 1:                                            R1
       hd : R.det * R.det = 1
       proof: take `det` of both sides of `hR`, then simplify that fact        R14, R15 → R16 → R17
  5. Rewrite the goal with `hc`, then `hA`. The two transposes cancel:         rw [hc, hA], R18 → R19
  6. The two scalars meet as `R.det * R.det`; use `hd`:                        R20 → R21, rw [hd], R22
-/
-- BEGIN SPEC
theorem orthogonal_mulVec_cross (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    R *ᵥ (a ⨯₃ b) = R.det • ((R *ᵥ a) ⨯₃ (R *ᵥ b)) :=
-- END SPEC
  by
    have hc : (R *ᵥ a) ⨯₃ (R *ᵥ b) = R.adjugateᵀ *ᵥ (a ⨯₃ b) := by
      ext i
      fin_cases i <;>
        simp [cross_apply, adjugate_fin_three, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    rw [mem_orthogonalGroup_iff] at hR
    have hA : R.adjugate = R.det • Rᵀ := by
      rw [← Matrix.mul_one R.adjugate, ← hR, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul,
        Matrix.one_mul]
    have hd : R.det * R.det = 1 := by
      have h := congrArg det hR
      rw [det_mul, det_transpose, det_one] at h
      exact h
    rw [hc, hA, transpose_smul, transpose_transpose, smul_mulVec, smul_smul, hd, one_smul]

/- SKELETON · rotation_mulVec_cross
  1. Split the membership: `hR : R ∈ orthogonalGroup (Fin 3) ℝ ∧ R.det = 1`:    R23
  2. Rewrite with the theorem above, giving it the first half of `hR`:         R24
  3. Replace `R.det` with the second half; the scalar `1` disappears:          rw [hR.2], R22
-/
-- BEGIN SPEC
theorem rotation_mulVec_cross (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    R *ᵥ (a ⨯₃ b) = (R *ᵥ a) ⨯₃ (R *ᵥ b) :=
-- END SPEC
  by
    rw [mem_specialOrthogonalGroup_iff] at hR
    rw [orthogonal_mulVec_cross R hR.1, hR.2, one_smul]

-- BEGIN SPEC
def D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
-- END SPEC

/- SKELETON · mirror_mem_orthogonalGroup
  1. Membership → the equation `D * Dᵀ = 1`; replace `D` by its body:           R8, rw [D]
  2. Matrix equation → nine entry goals; `simp` closes each:                   R2, R3
-/
-- BEGIN SPEC
theorem mirror_mem_orthogonalGroup : D ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
-- END SPEC
  by
    rw [mem_orthogonalGroup_iff, D]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/- SKELETON · mirror_mulVec_cross_ne
  1. Assume the two vectors are equal, `h : … = …`; the goal is `False`:        intro h
  2. Compare one coordinate. Which one shows the mirror?                       R25
  3. Evaluate that fact to an equation between numbers (`simp` must also
     unfold the name `D`); it is false:                                        R26 with D, R4 → R27
-/
-- BEGIN SPEC
theorem mirror_mulVec_cross_ne :
    D *ᵥ (![1, 0, 0] ⨯₃ ![0, 1, 0]) ≠ (D *ᵥ ![1, 0, 0]) ⨯₃ (D *ᵥ ![0, 1, 0]) :=
-- END SPEC
  by
    intro h
    have h2 := congrFun h 2
    simp [D, cross_apply, mulVec_diagonal] at h2
    norm_num at h2

end M381

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Expanding everything at once fails: the polynomial identity is true only because `R * Rᵀ = 1`, and
    `ring` cannot use that. Separate the part that holds for every matrix (R4–R7) from the part that
    needs orthogonality (R9–R17). For the mirror, look at the coordinate that `D` flips.
H2. For every matrix, `(R *ᵥ a) ⨯₃ (R *ᵥ b) = R.adjugateᵀ *ᵥ (a ⨯₃ b)`: the entries of the adjugate are
    the 2×2 minors that a cross product computes. Prove it by coordinates. Then remove the adjugate with
    `R.adjugate * R = R.det • 1` (R11). A rotation is the case `R.det = 1` of the first theorem.
H3. `hc` by `ext i; fin_cases i <;> simp [cross_apply, adjugate_fin_three, mulVec, dotProduct,
    Fin.sum_univ_three] <;> ring`. `hA : R.adjugate = R.det • Rᵀ` by
    `rw [← Matrix.mul_one R.adjugate, ← hR, ← Matrix.mul_assoc, adjugate_mul, …]`.
    `hd : R.det * R.det = 1` from `congrArg det hR`. End with `rw [hc, hA, transpose_smul, …]`.
    Mirror: `congrFun h 2`, then `simp [D, cross_apply, mulVec_diagonal] at …`, then R27.
-/
