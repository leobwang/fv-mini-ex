/- M370 | SE(3) inverse, and rigid motions preserve geometry | 10-15 min | SE(3), specialOrthogonalGroup, coercions, mulVec, dotProduct, mathlib
GOAL
  A rigid transform `A : SE3` is a rotation `A.R` (a 3×3 real matrix with `RᵀR = 1` and `det R = 1`,
  i.e. an element of SO(3)) and a translation `A.t`. It moves a point `x` to `A.act x = R x + t`.
  Prove that `A.inv = (R⁻¹, -(R⁻¹ t))` undoes `A` on both sides, and that `A` preserves dot products of
  displacements (`o` is a base point, `x - o` a displacement), hence lengths and angles.
  `A.comp B` (first `B`, then `A`) is part of the topic's frozen SE3 block; no proof here needs it.

GUIDE
  Entries R1–R21: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace M370

-- BEGIN SPEC
structure SE3 where
  R : Matrix.specialOrthogonalGroup (Fin 3) ℝ
  t : Fin 3 → ℝ

def SE3.act (T : SE3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (T.R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x + T.t

def SE3.comp (A B : SE3) : SE3 :=
  ⟨A.R * B.R, (A.R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ B.t + A.t⟩
-- END SPEC

-- BEGIN SPEC
def SE3.inv (A : SE3) : SE3 :=
  ⟨A.R⁻¹, -(((A.R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ A.t)⟩
-- END SPEC

/- SKELETON · inv_act_act
  1. Prove that the two matrices cancel, `h : ↑A.R⁻¹ * ↑A.R = 1`:               R1
       (`↑` is infoview notation: type it as in Traps, "Typing a cast")
       proof: R3 → R4 → R6
  2. Unfold the two definitions the goal uses:                                 R2
  3. Distribute `↑A.R⁻¹` over the `+`, then join the two matrices on `x`:       R7 → R9
  4. Substitute the fact; the identity matrix disappears:                      rw [h], R10
  5. Cancel the translation:                                                   R11
-/
-- BEGIN SPEC
theorem inv_act_act (A : SE3) (x : Fin 3 → ℝ) : A.inv.act (A.act x) = x :=
-- END SPEC
  by
    have h : ((A.R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
        * (A.R : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
    simp only [SE3.act, SE3.inv]
    rw [mulVec_add, mulVec_mulVec, h, one_mulVec, add_neg_cancel_right]

/- SKELETON · act_inv_act
  1. The other order, `h : ↑A.R * ↑A.R⁻¹ = 1`:                                  R1
       (type it as in Traps, "Typing a cast")
       proof: R3 → R5 → R6
  2. Unfold the definitions:                                                   R2
  3. Distribute `↑A.R` over the `+`, then move the `-` outside:                 R7 → R8
  4. Join the matrices, once on `y` and once on `A.t`:                         R9, R9
  5. Substitute the fact; remove the identity matrix twice:                    rw [h], R10, R10
  6. Cancel the translation:                                                   R12
-/
-- BEGIN SPEC
theorem act_inv_act (A : SE3) (y : Fin 3 → ℝ) : A.act (A.inv.act y) = y :=
-- END SPEC
  by
    have h : (A.R : Matrix (Fin 3) (Fin 3) ℝ)
        * ((A.R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
    simp only [SE3.act, SE3.inv]
    rw [mulVec_add, mulVec_neg, mulVec_mulVec, mulVec_mulVec, h, one_mulVec, one_mulVec,
      neg_add_cancel_right]

/- SKELETON · act_dotProduct_act
  1. Orthogonality as an equation, `h : (↑A.R)ᵀ * ↑A.R = 1`:                    R1
       (type it as in Traps, "Typing a cast")
       it is the first half of what `A.R` carries:   R13 → R14 → R15
  2. A displacement only rotates, for any two points:                          R1
       hd : ∀ u v, A.act u - A.act v = ↑A.R *ᵥ (u - v)
       proof: intro u v, then R2 → R16 → R17
  3. Use it on both sides of the dot product:                                  R21, R21
  4. Move both matrices onto the left vector, where they meet as `RᵀR`:         R18 → R19
  5. Substitute the fact; remove the identity matrix:                          rw [h], R20
-/
-- BEGIN SPEC
theorem act_dotProduct_act (A : SE3) (o x y : Fin 3 → ℝ) :
    (A.act x - A.act o) ⬝ᵥ (A.act y - A.act o) = (x - o) ⬝ᵥ (y - o) :=
-- END SPEC
  by
    have h : (A.R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (A.R : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
      have hR := A.R.property
      rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff'] at hR
      exact hR.1
    have hd : ∀ u v, A.act u - A.act v = (A.R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (u - v) := by
      intro u v
      simp only [SE3.act]
      rw [add_sub_add_right_eq_sub, ← mulVec_sub]
    rw [hd, hd, dotProduct_mulVec, vecMul_mulVec, h, vecMul_one]

end M370

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each proof needs one fact about matrices, not about points: `R⁻¹R = 1`, `RR⁻¹ = 1`, `RᵀR = 1`. The first two
    are the group law of SO(3) seen through the cast `↑` (R3–R6). The third is the membership proof
    stored inside `A.R` (R13–R15).
H2. Prove that fact first with `have h`. Then unfold with `simp only [SE3.act, SE3.inv]` and use
    `rw` until the two matrices stand side by side as one product (R7–R9, or R18–R19), so that
    `rw [h]` finds it. For the dot product, first show that the translation drops out (R16, R17).
H3. First theorem: `h` by `rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]`; after unfolding,
    `rw [mulVec_add, mulVec_mulVec, h, …]`. Second: the same with `mul_inv_cancel` and `mulVec_neg`.
    Third: `rw [hd, hd, dotProduct_mulVec, vecMul_mulVec, h, …]`.
-/
