/- E184 | A yaw rotation lies in SO(3) | 2-3 min | Matrix, specialOrthogonalGroup, det_fin_three, ext, fin_cases, linarith, mathlib
GOAL
  A robot that turns by an angle `θ` (in radians) about its vertical z axis ("yaw") rotates every point of 3-D
  space by the 3×3 real matrix `Rz θ` below. SO(3), written `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, is the
  set of all rotation matrices: the real 3×3 matrices `A` with `Aᵀ * A = 1` (`Aᵀ` is the transpose, `1` the
  identity matrix) and determinant `A.det = 1`. Prove that `Rz θ` is in SO(3) for every `θ`.

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace E184

-- BEGIN SPEC
noncomputable def Rz (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0;
     Real.sin θ,  Real.cos θ, 0;
     0,           0,          1]
-- END SPEC

/- SKELETON · Rz_mem_SO3
  1. Membership → "orthogonal and determinant 1", then two goals:           R1, refine ⟨?_, ?_⟩
  2. Orthogonal:
       membership → the equation (Rz θ)ᵀ * Rz θ = 1                         R2
       matrix equation → nine entry goals                                   R3, R4
       evaluate the entries with one `simp` (R9, R10 need no name):         R5–R10
         five goals close; the four of the upper-left 2×2 block are left, the first one
         Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1
       finish all four                                                      R12
  3. Determinant:
       expand and evaluate with one `simp`                                  R11 with R5, R9
         Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1
       finish                                                               R12
-/
-- BEGIN SPEC
theorem Rz_mem_SO3 (θ : ℝ) : Rz θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
-- END SPEC
  by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff']
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Rz, Matrix.mul_apply, Fin.sum_univ_three]
      all_goals linarith [Real.sin_sq_add_cos_sq θ]
    · simp [Rz, Matrix.det_fin_three]
      linarith [Real.sin_sq_add_cos_sq θ]

end E184

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Membership in SO(3) is a conjunction in disguise. Turn it into two equations first (R1, R2), one about
    matrices and one about a number.
H2. Orthogonality: compare entries (R3, R4) and let `simp` compute them (R5–R10). Determinant: expand it (R11).
    Both end in `cos² + sin² = 1`, which `simp` does not see in this form; hand the fact to `linarith` (R12).
H3. Orthogonality: `ext i j; fin_cases i <;> fin_cases j <;> simp [Rz, Matrix.mul_apply, Fin.sum_univ_three]`,
    then `all_goals linarith [Real.sin_sq_add_cos_sq θ]`. Determinant: `simp [Rz, Matrix.det_fin_three]`, then
    the same `linarith`.
-/
