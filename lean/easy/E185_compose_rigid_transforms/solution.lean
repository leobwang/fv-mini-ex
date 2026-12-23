/- E185 | Composing rigid transforms | 2-3 min | SE(3), rotation matrices, SO(3) subtype coercion, Submonoid.coe_mul, Matrix.mulVec, structure, mathlib
GOAL
  A rigid transform is a pair (R, t): a rotation matrix `R` in SO(3) (3 × 3 real, R Rᵀ = 1, det R = 1)
  and a translation vector `t` in ℝ³. It moves a point `x` to `act x = R x + t`. With frames
  world ← A ← B, `A` maps A-coordinates to world and `B` maps B-coordinates to A-coordinates. Their
  composition is `comp A B = (R_A R_B, R_A t_B + t_A)`; `R_A R_B` is again in SO(3) because the
  product is taken in Mathlib's group `Matrix.specialOrthogonalGroup (Fin 3) ℝ`.
  Prove `(A.comp B).act x = A.act (B.act x)`: one composed transform does the work of the two in turn.

GUIDE
  Entries R1–R5: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace E185

-- BEGIN SPEC
-- A rigid transform of ℝ³: rotation `R` in SO(3), translation `t`.
structure SE3 where
  R : Matrix.specialOrthogonalGroup (Fin 3) ℝ
  t : Fin 3 → ℝ

-- Apply the transform to a point: rotate, then translate.
def SE3.act (T : SE3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (T.R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x + T.t

-- `A.comp B`: first `B`, then `A` (frames world ← A ← B).
def SE3.comp (A B : SE3) : SE3 :=
  ⟨A.R * B.R, (A.R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ B.t + A.t⟩
-- END SPEC

/- SKELETON · comp_act
  1. Unfold `act` and `comp` on both sides; only R's, t's and `x` are left:   R1
  2. Left side: the matrix of the product → the product of the matrices:      R2
  3. Right side: distribute `A.R` over `B.R x + B.t`:                         R3
  4. Right side: two matrices applied in turn → one product applied once:     R4
  5. The sides now differ only in the brackets of a sum of three vectors:     R5
-/
-- BEGIN SPEC
theorem comp_act (A B : SE3) (x : Fin 3 → ℝ) : (A.comp B).act x = A.act (B.act x) :=
-- END SPEC
  by
    simp only [SE3.act, SE3.comp]
    rw [Submonoid.coe_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

end E185

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write both sides with R's and t's (R1). On paper: (R_A R_B) x + (R_A t_B + t_A) on the left,
    R_A (R_B x + t_B) + t_A on the right. Which laws of matrices and vectors turn one into the other?
H2. After `simp only [SE3.act, SE3.comp]`, push the cast `↑` through `A.R * B.R` (R2), distribute on
    the right (R3), merge `↑A.R *ᵥ ↑B.R *ᵥ x` into one product (R4), then regroup the sum (R5).
H3. `simp only [SE3.act, SE3.comp]`, then
    `rw [Submonoid.coe_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]`.
-/
