/- Guide for M374 (Differential-drive arc odometry solves the unicycle model).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. Where a step
adds a hypothesis, `G` is the goal and `g` finishes the example.
Part W: worked combinations on functions that are NOT the exercise's (a mass on a spring, exponentials).
Assumed: Lean basics.
-/
import Mathlib

open Real

namespace M374Guide

/-! # Part R · Reference entries -/

/-! ## Adding facts and splitting -/

/-! ### R1. `have h : T := proof` · context gains `h : T`; goal unchanged -/
example (T G : Prop) (p : T) (g : T → G) : G := by
  have h : T := p
  exact g h

/-! ### R2. `refine ⟨?_, ?_, hC⟩` · goal list: one goal per `?_`; a part you already have goes in directly -/
example (A B C : Prop) (ha : A) (hb : B) (hC : C) : A ∧ B ∧ C := by
  refine ⟨?_, ?_, hC⟩
  exacts [ha, hb]

/-! ## Building a derivative fact from the inside out -/

/-! ### R3. `hasDerivAt_id' t` · context: the function `x ↦ x` has derivative `1` at `t` -/
example (t : ℝ) (G : Prop) (g : HasDerivAt (fun x : ℝ => x) 1 t → G) : G := by
  have h := hasDerivAt_id' t
  exact g h

/-! ### R4. `hf.const_mul c` · context: `f` with derivative `f'` → `c * f` with derivative `c * f'` -/
example (f : ℝ → ℝ) (f' c t : ℝ) (hf : HasDerivAt f f' t) (G : Prop)
    (g : HasDerivAt (fun x => c * f x) (c * f') t → G) : G := by
  have h := hf.const_mul c
  exact g h

/-! ### R5. `hf.const_add c` · context: `c + f`, same derivative -/
example (f : ℝ → ℝ) (f' c t : ℝ) (hf : HasDerivAt f f' t) (G : Prop)
    (g : HasDerivAt (fun x => c + f x) f' t → G) : G := by
  have h := hf.const_add c
  exact g h

/-! ### R6. `hf.sub_const c` · context: `f - c`, same derivative -/
example (f : ℝ → ℝ) (f' c t : ℝ) (hf : HasDerivAt f f' t) (G : Prop)
    (g : HasDerivAt (fun x => f x - c) f' t → G) : G := by
  have h := hf.sub_const c
  exact g h

/-! ### R7. `hf.const_sub c` · context: `c - f`, derivative negated -/
example (f : ℝ → ℝ) (f' c t : ℝ) (hf : HasDerivAt f f' t) (G : Prop)
    (g : HasDerivAt (fun x => c - f x) (-f') t → G) : G := by
  have h := hf.const_sub c
  exact g h

/-! ### R8. `hf.sin` · context: chain rule for `sin (f x)` -/
example (f : ℝ → ℝ) (f' t : ℝ) (hf : HasDerivAt f f' t) (G : Prop)
    (g : HasDerivAt (fun x => sin (f x)) (cos (f t) * f') t → G) : G := by
  have h := hf.sin
  exact g h

/-! ### R9. `hf.cos` · context: chain rule for `cos (f x)`; note the minus sign -/
example (f : ℝ → ℝ) (f' t : ℝ) (hf : HasDerivAt f f' t) (G : Prop)
    (g : HasDerivAt (fun x => cos (f x)) (-sin (f t) * f') t → G) : G := by
  have h := hf.cos
  exact g h

/-! ### R17. `hf.add hk` · context: the sum of two functions -/
example (f k : ℝ → ℝ) (f' k' t : ℝ) (hf : HasDerivAt f f' t) (hk : HasDerivAt k k' t) (G : Prop)
    (g : HasDerivAt (f + k) (f' + k') t → G) : G := by
  have h := hf.add hk
  exact g h

/-! ### R18. `hf.sub hk` · context: the difference of two functions -/
example (f k : ℝ → ℝ) (f' k' t : ℝ) (hf : HasDerivAt f f' t) (hk : HasDerivAt k k' t) (G : Prop)
    (g : HasDerivAt (f - k) (f' - k') t → G) : G := by
  have h := hf.sub hk
  exact g h

/-! ## From the derivative fact to the goal -/

/-! ### R10. `refine h.congr_deriv ?_` · goal: a `HasDerivAt` → an equation between the two derivatives -/
example (f : ℝ → ℝ) (a b t : ℝ) (h : HasDerivAt f a t) (hab : a = b) : HasDerivAt f b t := by
  refine h.congr_deriv ?_
  exact hab

/-! ### R11. The same when the goal's function is a definition · goal
`h` shows the formula, the goal shows the name `ramp k`. `refine` unfolds the name by itself. -/
def ramp (k s : ℝ) : ℝ := 3 + k * s
example (k a b t : ℝ) (h : HasDerivAt (fun s => 3 + k * s) a t) (hab : a = b) :
    HasDerivAt (ramp k) b t := by
  refine h.congr_deriv ?_
  exact hab

/-! ## Algebra -/

/-! ### R12. `field_simp` · goal: denominators cleared; closes the goal if nothing else is left
It needs each denominator to be nonzero, from a hypothesis such as `hc : c ≠ 0` or `hc : 0 < c`. -/
example (a b c : ℝ) (hc : c ≠ 0) (h : a = c * b) : a / c = b := by
  field_simp
  exact h

/-! ### R13. `simp only [D]` · goal: the name `D` → its body -/
def D (a b : ℝ) : ℝ := a * b + 1
example (a b : ℝ) (P : ℝ → Prop) (h : P (a * b + 1)) : P (D a b) := by
  simp only [D]
  exact h

/-! ### R14. `ring` · closes an identity of commutative rings; treats `sin u` and `u⁻¹` as unknowns -/
example (a b c : ℝ) : a + b / c * (a - b) - a = b / c * a - b / c * b := by ring

/-! ### R15. `linear_combination c * h` · closes a goal that is `c` times the equation `h`, up to `ring` -/
example (a b c : ℝ) (h : a = b) : a * c + 1 = c * b + 1 := by
  linear_combination c * h

/-! ### R16. `sin_sq_add_cos_sq u` · context: `sin u ^ 2 + cos u ^ 2 = 1` -/
example (u : ℝ) (G : Prop) (g : sin u ^ 2 + cos u ^ 2 = 1 → G) : G := by
  have h := sin_sq_add_cos_sq u
  exact g h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Inside out, then fix the derivative: R3, R4, R8, R4, then R10, R11, R12
`spring a k` is the position at time `s` of a mass that swings with frequency `k` and top speed `a`. -/
noncomputable def spring (a k s : ℝ) : ℝ := a / k * sin (k * s)
example (a k t : ℝ) (hk : k ≠ 0) : HasDerivAt (spring a k) (a * cos (k * t)) t := by
  have h1 := (hasDerivAt_id' t).const_mul k
  have h2 := h1.sin
  have h3 := h2.const_mul (a / k)
  refine h3.congr_deriv ?_
  field_simp

/-! ### W2. `sin² + cos² = 1` with a coefficient: R16 inside R15 -/
example (a u : ℝ) : a * sin u ^ 2 - a = -(a * cos u ^ 2) := by
  linear_combination a * sin_sq_add_cos_sq u

/-! ### W3. An algebra fact `h` used through `linear_combination`: R4, R17, R10, R15
`hq.exp` is the chain rule for `exp (q x)`, in the pattern of R8. -/
example (p q : ℝ → ℝ) (m n c k t : ℝ) (hp : HasDerivAt p (m * exp (q t)) t) (hq : HasDerivAt q n t)
    (h : m + c * n = k) : HasDerivAt (fun x => p x + c * exp (q x)) (k * exp (q t)) t := by
  have he := hq.exp.const_mul c
  refine (hp.add he).congr_deriv ?_
  linear_combination exp (q t) * h

end M374Guide
