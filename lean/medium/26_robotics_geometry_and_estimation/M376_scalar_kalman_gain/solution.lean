/- M376 | The scalar Kalman gain minimises posterior variance | 15-20 min | Kalman filter, Var, IndepFun, MemLp, completing the square, field_simp, positivity, mathlib
GOAL
  A robot estimates one number, its position `x`. Its prior estimate is `x + E` (`E` is the prior error)
  and its sensor reads `x + V` (`V` is the noise). `E` and `V` are independent and square-integrable.
  `update K xhat z = xhat + K (z - xhat)` moves the estimate `xhat` towards the reading `z` by the gain `K`.
  Prove that (1) the error left after the update has variance `postVar K P R = (1 - K)² P + K² R`, where
  `P = Var E` and `R = Var V`; (2) the Kalman gain `gain P R = P / (P + R)` makes `postVar` least among
  all real gains; (3) the variance is then `P R / (P + R)`, at most `P` and at most `R`.
  (2) and (3) assume `P > 0` and `R > 0`. In (1) `x`, `E` and `V` are functions of the random outcome `ω`;
  a fixed position is a constant function `x`, but (1) holds for any `x`. (1) also needs no zero means: it is
  about the variance. The variance is the mean squared error exactly when the updated error has mean 0; that holds
  for every gain `K` if `E` and `V` both have mean 0.

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open MeasureTheory ProbabilityTheory

namespace M376

-- BEGIN SPEC
/-- The new estimate: move `xhat` towards the measurement `z` by the gain `K`. -/
def update (K xhat z : ℝ) : ℝ := xhat + K * (z - xhat)

/-- Error variance after an update with gain `K`: `P` is the prior variance, `R` the noise variance. -/
def postVar (K P R : ℝ) : ℝ := (1 - K) ^ 2 * P + K ^ 2 * R

/-- The scalar Kalman gain. -/
noncomputable def gain (P R : ℝ) : ℝ := P / (P + R)
-- END SPEC

/- SKELETON · variance_update_error
  1. The error is a sum of two scaled variables, and `x` drops out:            R1
       h : (fun ω => update K (x ω + E ω) (x ω + V ω) - x ω)
             = (fun ω => (1 - K) * E ω) + (fun ω => K * V ω)
       proof: R2 → R3, R4 → R5
       before R5 the goal is
         x ω + E ω + K * (x ω + V ω - (x ω + E ω)) - x ω = (1 - K) * E ω + K * V ω
  2. The two scaled variables are independent:                                 R1, R6
       hi : (fun ω => (1 - K) * E ω) ⟂ᵢ[μ] (fun ω => K * V ω)
  3. Substitute `h`, then split the variance with `hi`; the lemma also
     wants both scaled variables square-integrable:                            rw [h], R8 with R7, R7
       now the left side is
         Var[fun x => (1 - K) * E x; μ] + Var[fun x => K * V x; μ]
  4. Pull each constant out, squared:                                          R9, R9
  5. Unfold `postVar`; both sides are then the same:                           R3
-/
-- BEGIN SPEC
theorem variance_update_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x E V : Ω → ℝ) (hE : MemLp E 2 μ) (hV : MemLp V 2 μ)
    (hEV : E ⟂ᵢ[μ] V) (K : ℝ) :
    Var[fun ω => update K (x ω + E ω) (x ω + V ω) - x ω; μ] = postVar K Var[E; μ] Var[V; μ] :=
-- END SPEC
  by
    have h : (fun ω => update K (x ω + E ω) (x ω + V ω) - x ω)
        = (fun ω => (1 - K) * E ω) + (fun ω => K * V ω) := by
      funext ω
      simp only [update, Pi.add_apply]
      ring
    have hi : (fun ω => (1 - K) * E ω) ⟂ᵢ[μ] (fun ω => K * V ω) :=
      hEV.comp (measurable_const_mul (1 - K)) (measurable_const_mul K)
    -- WHY: `variance_add` matches `X + Y` (a sum of functions), so `h` is stated in that form
    rw [h, hi.variance_add (hE.const_mul (1 - K)) (hV.const_mul K), variance_const_mul,
      variance_const_mul]
    simp only [postVar]

/- SKELETON · postVar_gain_le
  1. Complete the square around the Kalman gain:                               R1
       h : postVar K P R = postVar (gain P R) P R + (P + R) * (K - gain P R) ^ 2
       proof: unfold both definitions, clear the fractions, finish             R3 → R11 → R5
  2. The added term is not negative:                                           R1, R10
       hs : 0 ≤ (P + R) * (K - gain P R) ^ 2
  3. The goal follows from `h` and `hs` by adding them:                        R12
-/
-- BEGIN SPEC
theorem postVar_gain_le (P R : ℝ) (hP : 0 < P) (hR : 0 < R) (K : ℝ) :
    postVar (gain P R) P R ≤ postVar K P R :=
-- END SPEC
  by
    have h : postVar K P R = postVar (gain P R) P R + (P + R) * (K - gain P R) ^ 2 := by
      simp only [postVar, gain]
      field_simp
      ring
    have hs : 0 ≤ (P + R) * (K - gain P R) ^ 2 := by positivity
    linarith

/- SKELETON · postVar_gain_eq
  1. The denominator is positive, `hS : 0 < P + R`:                            R1, R10
  2. The closed form:                                                          R1
       h : postVar (gain P R) P R = P * R / (P + R)
       proof: R3 → R11 → R5
  3. `h` is the first of the three claims; two are left:                       R13
  4. In each: substitute `h`, move the denominator to the right:               rw [h], R14
       now the goals are `P * R ≤ P * (P + R)` and `P * R ≤ R * (P + R)`
  5. Finish both; `linarith` fails, a product of hypotheses is needed:         R15
-/
-- BEGIN SPEC
theorem postVar_gain_eq (P R : ℝ) (hP : 0 < P) (hR : 0 < R) :
    postVar (gain P R) P R = P * R / (P + R) ∧
      postVar (gain P R) P R ≤ P ∧ postVar (gain P R) P R ≤ R :=
-- END SPEC
  by
    have hS : 0 < P + R := by positivity
    have h : postVar (gain P R) P R = P * R / (P + R) := by
      simp only [postVar, gain]
      field_simp
      ring
    refine ⟨h, ?_, ?_⟩
    · rw [h, div_le_iff₀ hS]
      nlinarith
    · rw [h, div_le_iff₀ hS]
      nlinarith

end M376

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) Write the error as `(1 - K) E + K V`: `x` cancels, and the variance of an independent sum splits
    (R6–R9). (2) `postVar` is a parabola in `K` with its lowest point at the gain, so complete the square.
    (3) Get the closed form first, then compare fractions.
H2. (1) `have h` (R2–R5) states the error as a sum of two functions, `have hi` (R6) their independence; then
    `rw` with R8 and R9. (2) The identity `h` in the SKELETON is proved by R3, R11, R5, and the rest is
    `0 ≤ (P + R) * (K - gain P R) ^ 2` (R10). (3) `rw [h, div_le_iff₀ hS]` in both bounds (R14).
H3. (1) `h`: `funext ω; simp only [update, Pi.add_apply]; ring`. `hi`:
    `hEV.comp (measurable_const_mul (1 - K)) (measurable_const_mul K)`. Then
    `rw [h, hi.variance_add (hE.const_mul (1 - K)) (hV.const_mul K), …]`.
    (2), (3) `h`: `simp only [postVar, gain]; field_simp; ring`. End (2) with `linarith`, (3) with `nlinarith`.
-/
