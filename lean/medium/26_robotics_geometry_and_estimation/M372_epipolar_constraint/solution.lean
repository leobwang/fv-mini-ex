/- M372 | The epipolar constraint and the essential matrix | 15-20 min | cross product, skew-symmetric matrix, mulVec, dotProduct, det, mathlib
GOAL
  Two cameras see one 3-D point: `X` holds its coordinates in the first camera frame, `X'` in the second.
  The frames are related by `R` (a 3×3 real matrix) and `t` (a vector): `X' = R X + t`. The image rays `x`,
  `x'` are the directions in which the two cameras see the point: `X = z • x` and `X' = z' • x'` with depths
  `z, z' ≠ 0`. `skew t` is the matrix of the cross product `v ↦ t × v`, and `essential R t = skew t * R`
  is the essential matrix `E`. Prove (a) that `skew t` is that matrix, (b) the epipolar constraint
  `x' · (E x) = 0`, which links the two images without the depths, and (c) that `E` is singular
  (`det E = 0`). `R` is any matrix here: none of the three facts uses that for real cameras `R` is a
  rotation (`Rᵀ R = 1`, `det R = 1`). (b) is true even for `z' = 0`; `z' ≠ 0` is assumed because a
  camera cannot see such a point, and it makes the proof shorter. Lens distortion and pixel units
  (focal length and image centre) are left out.
BANNED: grind, try?

GUIDE
  Entries R1–R25: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace M372

-- BEGIN SPEC
def skew (t : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -t 2, t 1; t 2, 0, -t 0; -t 1, t 0, 0]

def essential (R : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  skew t * R
-- END SPEC

/- SKELETON · skew_mulVec
  1. Write the cross product as an explicit vector `![…, …, …]`:               R2
  2. Vector equation → three coordinate goals:                                 R3, R4
  3. In each goal, evaluate the coordinate: `simp` with `skew` and the
     names that turn matrix times vector into a sum:                           R5–R8
       it leaves the two sides with their terms in a different order, e.g.
       -(t 2 * v 1) + t 1 * v 2 = t 1 * v 2 - t 2 * v 1
  4. Finish each of the three:                                                 R9
-/
-- BEGIN SPEC
theorem skew_mulVec (t v : Fin 3 → ℝ) : skew t *ᵥ v = t ⨯₃ v :=
-- END SPEC
  by
    rw [cross_apply]
    ext i
    fin_cases i <;> simp [skew, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/- SKELETON · epipolar_constraint
  1. First prove the constraint for the points themselves, not the rays:       R1
       h : X' ⬝ᵥ (essential R t *ᵥ X) = 0
       a. Solve the motion for the rotated point, `hR : R *ᵥ X = X' - t`:       R1
            proof: rw [hmove], R10
       b. Unfold `essential`; apply its two matrices one after the other:      R11 → R12
       c. Substitute hR, then turn `skew t` into a cross product:              rw [hR], rw [skew_mulVec]
       d. `t × t = 0`, so the translation drops out:                           R13 → R14 → R15
       e. `t × X'` is perpendicular to `X'`:                                   R16
  2. In h, replace the points by depth times ray:                              R17
  3. Move both depths out to the front:                                        R18 → R19 → R20
       h : z' • z • (x' ⬝ᵥ essential R t *ᵥ x) = 0
  4. A product is zero only if a factor is; the depths are not:                R21, R21, then R22, R22
-/
-- BEGIN SPEC
theorem epipolar_constraint (R : Matrix (Fin 3) (Fin 3) ℝ) (t X X' x x' : Fin 3 → ℝ) (z z' : ℝ)
    (hmove : X' = R *ᵥ X + t) (hx : X = z • x) (hx' : X' = z' • x') (hz : z ≠ 0) (hz' : z' ≠ 0) :
    x' ⬝ᵥ (essential R t *ᵥ x) = 0 :=
-- END SPEC
  by
    have h : X' ⬝ᵥ (essential R t *ᵥ X) = 0 := by
      have hR : R *ᵥ X = X' - t := by rw [hmove, add_sub_cancel_right]
      rw [essential, ← mulVec_mulVec, hR, skew_mulVec, map_sub, cross_self, sub_zero, dot_cross_self]
    rw [hx, hx', mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_zero, smul_eq_zero] at h
    exact (h.resolve_left hz').resolve_left hz

/- SKELETON · essential_det
  1. The skew factor alone is singular, `h : (skew t).det = 0`:                R1
       proof: `simp` with `skew` and the 3×3 determinant formula               R8, R23
              leaves  -(t 2 * t 0 * t 1) + t 1 * t 2 * t 0 = 0, then           R9
  2. Unfold `essential`; the determinant of a product is a product:            R11 → R24
  3. Substitute the fact; zero times anything:                                 rw [h], R25
-/
-- BEGIN SPEC
theorem essential_det (R : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ) : (essential R t).det = 0 :=
-- END SPEC
  by
    have h : (skew t).det = 0 := by
      simp [skew, det_fin_three]
      ring
    rw [essential, det_mul, h, zero_mul]

end M372

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (a) and the determinant are computations with coordinates. The constraint is not: `E X` is
    `t × (R X)`, and `R X` differs from `X'` only by `t`. What is `t × t`, and what is `X' · (t × X')`?
H2. For the constraint, prove `X' ⬝ᵥ (essential R t *ᵥ X) = 0` first with `have h` (R11–R16, using
    `skew_mulVec`). Then rewrite `X` and `X'` inside `h`, pull the depths out (R17–R20), split
    "product = 0" into an "or" (R21) and rule out the two depths with `hz'` and `hz` (R22). For the
    determinant, prove `(skew t).det = 0` first (R23, R9): `R` plays no role.
H3. (a) `rw [cross_apply]; ext i; fin_cases i <;> simp [skew, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring`.
    (b) the first fact, after `hR`: `rw [essential, ← mulVec_mulVec, hR, skew_mulVec, map_sub, cross_self, …]`;
    then `rw [hx, hx', mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_zero, smul_eq_zero] at h`,
    and drop the two impossible cases with `h.resolve_left …`, first for `hz'`, then for `hz`.
    (c) `simp [skew, det_fin_three]`, then `ring`; and `rw [essential, det_mul, h, …]`.
-/
