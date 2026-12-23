/- H233 | Torque-free rigid body: two conserved quantities and minor-axis stability | 45-75 min | HasDerivAt, congr_deriv, is_const_of_deriv_eq_zero, linear_combination, le_div_iff₀, mathlib
GOAL
  A rigid body tumbles with no torque on it (a satellite, a book thrown in the air). In axes fixed to
  the body and aligned with its principal axes, the positive reals `I1 I2 I3` are its moments of inertia
  (resistance to spinning about each axis) and `w1 t, w2 t, w3 t` are the components of its angular
  velocity at time `t`. They satisfy Euler's equations, the three differential equations in `EulerSol`.
  Prove, for all positive moments, every solution and every time `t`:
    1. `TwoKE`, twice the kinetic energy, equals its value at time 0.
    2. `LSq`, the squared length of the angular momentum `(I1·w1, I2·w2, I3·w3)`, equals its value at 0.
    3. If `0 < I1 < I2 ≤ I3`, spin about axis 1 (the axis of the smallest moment) is stable: the off-axis part
       `w2² + w3²` never exceeds its value at time 0 times the constant `I3(I3 - I1) / (I2(I2 - I1))`.
  Solutions are given, not constructed: nothing here says that one exists.

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H233

-- BEGIN SPEC
/-- Euler's equations for a torque-free rigid body with principal moments `I1 I2 I3`. -/
structure EulerSol (I1 I2 I3 : ℝ) (w1 w2 w3 : ℝ → ℝ) : Prop where
  eq1 : ∀ t, HasDerivAt w1 ((I2 - I3) / I1 * w2 t * w3 t) t
  eq2 : ∀ t, HasDerivAt w2 ((I3 - I1) / I2 * w3 t * w1 t) t
  eq3 : ∀ t, HasDerivAt w3 ((I1 - I2) / I3 * w1 t * w2 t) t

/-- Twice the kinetic energy of rotation at time `t`. -/
def TwoKE (I1 I2 I3 : ℝ) (w1 w2 w3 : ℝ → ℝ) (t : ℝ) : ℝ :=
  I1 * w1 t ^ 2 + I2 * w2 t ^ 2 + I3 * w3 t ^ 2

/-- The squared length of the angular momentum at time `t`. -/
def LSq (I1 I2 I3 : ℝ) (w1 w2 w3 : ℝ → ℝ) (t : ℝ) : ℝ :=
  (I1 * w1 t) ^ 2 + (I2 * w2 t) ^ 2 + (I3 * w3 t) ^ 2
-- END SPEC

/-- MILESTONE (optional: change or delete): the energy has derivative 0 at every time. -/
theorem hasDerivAt_twoKE {I1 I2 I3 : ℝ} {w1 w2 w3 : ℝ → ℝ} (h1 : 0 < I1) (h2 : 0 < I2) (h3 : 0 < I3)
    (hs : EulerSol I1 I2 I3 w1 w2 w3) (t : ℝ) : HasDerivAt (TwoKE I1 I2 I3 w1 w2 w3) 0 t := by
  sorry

/-- MILESTONE (optional: change or delete): so has the squared angular momentum. -/
theorem hasDerivAt_lSq {I1 I2 I3 : ℝ} {w1 w2 w3 : ℝ → ℝ} (h1 : 0 < I1) (h2 : 0 < I2) (h3 : 0 < I3)
    (hs : EulerSol I1 I2 I3 w1 w2 w3) (t : ℝ) : HasDerivAt (LSq I1 I2 I3 w1 w2 w3) 0 t := by
  sorry

/-- MILESTONE (optional: change or delete): a function with derivative 0 everywhere keeps its value. -/
theorem eq_at_zero {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 := by
  sorry

/- SKELETON · twoKE_conserved
  1. Prove `hasDerivAt_twoKE`.
       Build `h : HasDerivAt (…) (…) t` for the sum of three terms `I * w ^ 2`. For each term:
       take its equation from `hs`, square, multiply by the constant:         R1 → R2 → R3
       add the three terms:                                                   R4
       swap the ugly derivative in `h` for `0`:                               R5
       CHECKPOINT, an equation between numbers:
         ⊢ I1 * (↑2 * w1 t ^ (2 - 1) * ((I2 - I3) / I1 * w2 t * w3 t)) +
               I2 * (↑2 * w2 t ^ (2 - 1) * ((I3 - I1) / I2 * w3 t * w1 t)) +
             I3 * (↑2 * w3 t ^ (2 - 1) * ((I1 - I2) / I3 * w1 t * w2 t)) = 0
       clear the denominators, then finish:                                   R6 → R7
  2. Prove `eq_at_zero` from Mathlib's theorem on zero derivatives:            R8
       its two side goals:                                                    R9, R10
  3. Put the two milestones together.
-/
-- BEGIN SPEC
theorem twoKE_conserved {I1 I2 I3 : ℝ} {w1 w2 w3 : ℝ → ℝ} (h1 : 0 < I1) (h2 : 0 < I2) (h3 : 0 < I3)
    (hs : EulerSol I1 I2 I3 w1 w2 w3) (t : ℝ) :
    TwoKE I1 I2 I3 w1 w2 w3 t = TwoKE I1 I2 I3 w1 w2 w3 0 :=
-- END SPEC
  sorry

/- SKELETON · lSq_conserved
  1. Prove `hasDerivAt_lSq`. Same entries as `hasDerivAt_twoKE`, but look at where the square sits
     in `LSq`: that decides the order of R2 and R3.                           R1–R7
  2. Finish with `eq_at_zero`.
-/
-- BEGIN SPEC
theorem lSq_conserved {I1 I2 I3 : ℝ} {w1 w2 w3 : ℝ → ℝ} (h1 : 0 < I1) (h2 : 0 < I2) (h3 : 0 < I3)
    (hs : EulerSol I1 I2 I3 w1 w2 w3) (t : ℝ) :
    LSq I1 I2 I3 w1 w2 w3 t = LSq I1 I2 I3 w1 w2 w3 0 :=
-- END SPEC
  sorry

/-- MILESTONE (optional: change or delete): a conserved quantity that does not mention `w1`. -/
theorem offAxis_conserved {I1 I2 I3 : ℝ} {w1 w2 w3 : ℝ → ℝ} (h1 : 0 < I1) (h2 : 0 < I2) (h3 : 0 < I3)
    (hs : EulerSol I1 I2 I3 w1 w2 w3) (t : ℝ) :
    I2 * (I2 - I1) * w2 t ^ 2 + I3 * (I3 - I1) * w3 t ^ 2
      = I2 * (I2 - I1) * w2 0 ^ 2 + I3 * (I3 - I1) * w3 0 ^ 2 := by
  sorry

/-- MILESTONE (optional: change or delete): the coefficient of `w2 ^ 2` is the smaller one. -/
theorem coeff_le {I1 I2 I3 : ℝ} (h1 : 0 < I1) (h12 : I1 < I2) (h23 : I2 ≤ I3) :
    I2 * (I2 - I1) ≤ I3 * (I3 - I1) := by
  sorry

/- SKELETON · minor_axis_stable
  1. Prove `offAxis_conserved`: two conserved quantities, one unwanted unknown `w1`.
       get both conservation facts at time `t`, unfold them:                  R11
       CHECKPOINT:
         hE : I1 * w1 t ^ 2 + I2 * w2 t ^ 2 + I3 * w3 t ^ 2
                = I1 * w1 0 ^ 2 + I2 * w2 0 ^ 2 + I3 * w3 0 ^ 2
         hL : (I1 * w1 t) ^ 2 + (I2 * w2 t) ^ 2 + (I3 * w3 t) ^ 2
                = (I1 * w1 0) ^ 2 + (I2 * w2 0) ^ 2 + (I3 * w3 0) ^ 2
       find the combination of `hL` and `hE` in which `w1` cancels:           R12
  2. Prove `coeff_le`: a product of larger factors is larger:                 R13, R18
  3. In the theorem, first prove `0 < I2 * (I2 - I1)`:                        R14, R18
     collect facts: `offAxis_conserved` at `t`, `coeff_le`.
  4. Clear the division in the goal:                                          R15 → R16
       CHECKPOINT:
         ⊢ (w2 t ^ 2 + w3 t ^ 2) * (I2 * (I2 - I1)) ≤ I3 * (I3 - I1) * (w2 0 ^ 2 + w3 0 ^ 2)
  5. The conserved quantity lies between the two sides. Raise one coefficient at time `t` and
     one at time 0 (which square each time?), then add everything up:         R17 → R18
-/
-- BEGIN SPEC
theorem minor_axis_stable {I1 I2 I3 : ℝ} {w1 w2 w3 : ℝ → ℝ} (h1 : 0 < I1) (h12 : I1 < I2)
    (h23 : I2 ≤ I3) (hs : EulerSol I1 I2 I3 w1 w2 w3) (t : ℝ) :
    w2 t ^ 2 + w3 t ^ 2 ≤ I3 * (I3 - I1) / (I2 * (I2 - I1)) * (w2 0 ^ 2 + w3 0 ^ 2) :=
-- END SPEC
  sorry

end H233

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. "Constant" means "derivative 0 everywhere". Differentiate term by term (R1–R4) and let Euler's
    equations cancel the products `w1 t * w2 t * w3 t`. For stability, no more calculus is needed: combine
    the two conserved quantities so that `w1` drops out, then compare coefficients.
H2. The derivative of the sum: R4 on R3 on R2, then `refine h.congr_deriv ?_` (R5) with R6 and R7. For
    `LSq` apply R3 before R2. The quantity without `w1` is `LSq - I1 * TwoKE`; R12 takes the same
    coefficients. With `A = I2 * (I2 - I1)` and `B = I3 * (I3 - I1)`, the last step is
    `A * (w2 t ^ 2 + w3 t ^ 2) ≤ A * w2 t ^ 2 + B * w3 t ^ 2 = A * w2 0 ^ 2 + B * w3 0 ^ 2 ≤ B * (w2 0 ^ 2 + w3 0 ^ 2)`.
H3. One term: `((hs.eq1 t).pow 2).const_mul I1` for `TwoKE`, `((hs.eq1 t).const_mul I1).pow 2` for `LSq`;
    then `(… .add …).add …`, `refine h.congr_deriv ?_`, `field_simp`, `ring`.
    `offAxis_conserved` ends with `linear_combination hL - I1 * hE`.
    Stability: `rw [div_mul_eq_mul_div, le_div_iff₀ hA]`, then `linarith` (R18) with `hQ` and
    `mul_le_mul_of_nonneg_right hAB (sq_nonneg _)` at `w3 t` and at `w2 0`.
-/
