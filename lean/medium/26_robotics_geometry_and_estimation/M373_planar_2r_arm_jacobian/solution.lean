/- M373 | Velocity kinematics and singularities of a planar 2R arm | 15-20 min | HasDerivAt, chain rule, Jacobian, Matrix.det, sin_add, linear_combination, mathlib
GOAL
  A planar 2R arm has two rigid links of lengths `l1`, `l2` and two rotating ("R") joints. `θ1` is the angle
  of link 1 from the x-axis, and `θ2` is the angle of link 2 measured from link 1. `fk` (forward kinematics)
  is the position `(x, y)` of the arm's tip. `jac` is its claimed Jacobian, the 2×2 matrix of partial
  derivatives: row 0 is for x and row 1 for y, column 0 is with respect to `θ1` and column 1 to `θ2`. Prove:
  (a) when the joints move along curves `θ1 θ2 : ℝ → ℝ` with angular velocities `ω1`, `ω2` at time `t`, the
      tip's velocity is `jac` times `(ω1, ω2)`, one equation for x and one for y;
  (b) `det jac = l1 * l2 * sin θ2`, whatever `θ1` is;
  (c) for links of positive length, `jac` is singular (`det = 0`) exactly when `sin θ2 = 0`: the arm is fully
      stretched or folded back on itself.
  Angles are real numbers, not reduced mod 2π. Joint limits, masses and torques are not modeled.

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace M373

-- BEGIN SPEC
noncomputable def fk (l1 l2 θ1 θ2 : ℝ) : ℝ × ℝ :=
  (l1 * Real.cos θ1 + l2 * Real.cos (θ1 + θ2), l1 * Real.sin θ1 + l2 * Real.sin (θ1 + θ2))
-- END SPEC

-- BEGIN SPEC
noncomputable def jac (l1 l2 θ1 θ2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-l1 * Real.sin θ1 - l2 * Real.sin (θ1 + θ2), -l2 * Real.sin (θ1 + θ2);
    l1 * Real.cos θ1 + l2 * Real.cos (θ1 + θ2), l2 * Real.cos (θ1 + θ2)]
-- END SPEC

/- SKELETON · hasDerivAt_fk
  1. The derivative of the angle of link 2 from the x-axis, BEFORE splitting,
     because both coordinates need it:                                        R1 with R2
       h12 : HasDerivAt (θ1 + θ2) (ω1 + ω2) t
  2. Split the two coordinates:                                               refine ⟨?_, ?_⟩
  3. x coordinate. Build its derivative from the inside out, as a fact `hx`:  R1
       cosine of each angle, times its link length, then the sum              R3 → R4 → R2
  4. `hx` has the right function but another formula for the derivative.
     Keep only the equation between the two formulas:                         R6
  5. Evaluate the entries of `jac` and the sum `(θ1 + θ2) t`:                 `simp` with R7, R8
     One equation in sines, cosines, `l1 l2 ω1 ω2` is left. Finish it:        R9
  6. y coordinate: steps 3–5 again, with the sine:                            R5 → R4 → R2, R6, R7, R8, R9
-/
-- BEGIN SPEC
theorem hasDerivAt_fk (l1 l2 : ℝ) (θ1 θ2 : ℝ → ℝ) (ω1 ω2 t : ℝ)
    (h1 : HasDerivAt θ1 ω1 t) (h2 : HasDerivAt θ2 ω2 t) :
    HasDerivAt (fun s => (fk l1 l2 (θ1 s) (θ2 s)).1)
        (jac l1 l2 (θ1 t) (θ2 t) 0 0 * ω1 + jac l1 l2 (θ1 t) (θ2 t) 0 1 * ω2) t ∧
      HasDerivAt (fun s => (fk l1 l2 (θ1 s) (θ2 s)).2)
        (jac l1 l2 (θ1 t) (θ2 t) 1 0 * ω1 + jac l1 l2 (θ1 t) (θ2 t) 1 1 * ω2) t :=
-- END SPEC
  by
    have h12 := h1.add h2
    refine ⟨?_, ?_⟩
    · have hx := (h1.cos.const_mul l1).add (h12.cos.const_mul l2)
      refine hx.congr_deriv ?_
      simp [jac]  -- WHY: `ring` alone does not know `(θ1 + θ2) t = θ1 t + θ2 t`
      ring
    · have hy := (h1.sin.const_mul l1).add (h12.sin.const_mul l2)
      refine hy.congr_deriv ?_
      simp [jac]
      ring

/- SKELETON · jac_det
  1. Unfold `jac`, then expand the 2×2 determinant into `a * d - b * c`:      rw [jac], R10
  2. Expand the sine and the cosine of `θ1 + θ2`:                             R11 → R12
  3. The two sides now differ by a multiple of `sin θ1 ^ 2 + cos θ1 ^ 2 - 1`.
     Find that multiple and close the goal:                                   R14 with R13
-/
-- BEGIN SPEC
theorem jac_det (l1 l2 θ1 θ2 : ℝ) : (jac l1 l2 θ1 θ2).det = l1 * l2 * Real.sin θ2 :=
-- END SPEC
  by
    rw [jac, det_fin_two_of, Real.sin_add, Real.cos_add]
    linear_combination (l1 * l2 * Real.sin θ2) * Real.sin_sq_add_cos_sq θ1

/- SKELETON · jac_singular_iff
  1. Replace the determinant by its closed form:                              rw [jac_det]
  2. A product is zero → one of the two factors is zero:                      R15
       ⊢ l1 * l2 = 0 ∨ Real.sin θ2 = 0 ↔ Real.sin θ2 = 0
  3. Drop the impossible side. It needs a proof of `¬l1 * l2 = 0`:            R16 with R17
-/
-- BEGIN SPEC
theorem jac_singular_iff (l1 l2 θ1 θ2 : ℝ) (hl1 : 0 < l1) (hl2 : 0 < l2) :
    (jac l1 l2 θ1 θ2).det = 0 ↔ Real.sin θ2 = 0 :=
-- END SPEC
  by
    rw [jac_det, mul_eq_zero, or_iff_right (mul_pos hl1 hl2).ne']

end M373

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (a) is the chain rule: the derivative of a sum of `l * cos (angle)` terms (R2–R5), whose formula you then
    compare with the entries of `jac` (R6). (b) is a trigonometric identity: angle addition (R11, R12), then
    `sin² + cos² = 1` for `θ1` (R13). (c) is (b) plus "a product is zero iff a factor is" (R15).
H2. (a) `have h12 := h1.add h2`, then for each coordinate a `have` built with dot notation, `refine
    hx.congr_deriv ?_`, `simp [jac]` and `ring`. (b) After R10–R12 use `linear_combination c * …` (R14):
    every term without `l1` cancels, and what multiplies `sin θ1 ^ 2 + cos θ1 ^ 2` on the left is `c`.
    (c) `rw` with (b), R15 and R16; the side fact comes from `mul_pos` (R17).
H3. (a) `have hx := (h1.cos.const_mul l1).add (h12.cos.const_mul l2)`; for y, `.sin` in place of `.cos`.
    (b) `linear_combination (l1 * l2 * Real.sin θ2) * Real.sin_sq_add_cos_sq θ1`.
    (c) `rw [jac_det, mul_eq_zero, or_iff_right (mul_pos hl1 hl2).ne']`.
-/
