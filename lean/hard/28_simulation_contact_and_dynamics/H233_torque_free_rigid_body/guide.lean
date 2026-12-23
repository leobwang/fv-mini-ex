/- Guide for H233 (Torque-free rigid body: two conserved quantities and minor-axis stability).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. When a step
changes the context instead, the goal is a bare `G`. A hypothesis `k` or `h` that finishes an example is
only there to show what the state became.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

namespace H233Guide

/-! # Part R · Reference entries -/

/-! ## Building a derivative -/

/-- A quantity `x` that decays at rate `c`. Used by R1 only. -/
structure Decay (c : ℝ) (x : ℝ → ℝ) : Prop where
  law : ∀ t, HasDerivAt x (-c * x t) t

/-! ### R1. `hs.field t` · context gains one equation of a structure, at time `t` -/
example (c : ℝ) (x : ℝ → ℝ) (t : ℝ) (G : Prop) (hs : Decay c x)
    (k : HasDerivAt x (-c * x t) t → G) : G := by
  have h := hs.law t
  exact k h

/-! ### R2. `HasDerivAt.pow` · `h.pow n` · context gains the derivative of `f ^ n` -/
example (f : ℝ → ℝ) (f' t : ℝ) (G : Prop) (h : HasDerivAt f f' t)
    (k : HasDerivAt (f ^ 2) (((2 : ℕ) : ℝ) * f t ^ (2 - 1) * f') t → G) : G := by
  have h' := h.pow 2
  exact k h'

/-! ### R3. `HasDerivAt.const_mul` · `h.const_mul a` · context gains the derivative of `a * f` -/
example (f : ℝ → ℝ) (a f' t : ℝ) (G : Prop) (h : HasDerivAt f f' t)
    (k : HasDerivAt (fun y => a * f y) (a * f') t → G) : G := by
  have h' := h.const_mul a
  exact k h'

/-! ### R4. `HasDerivAt.add` · `hf.add hg` · context gains the derivative of `f + g` -/
example (f g : ℝ → ℝ) (f' g' t : ℝ) (G : Prop) (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (k : HasDerivAt (f + g) (f' + g') t → G) : G := by
  have h := hf.add hg
  exact k h

/-! ### R5. `HasDerivAt.congr_deriv` · `refine h.congr_deriv ?_` · goal: a derivative → an equation -/
example (f : ℝ → ℝ) (a b t : ℝ) (h : HasDerivAt f a t) (k : a = b) : HasDerivAt f b t := by
  refine h.congr_deriv ?_
  exact k

/-! ## Finishing the algebra -/

/-! ### R6. `field_simp` · goal: denominators cancelled, using `ha : 0 < a` from the context -/
example (a b c d : ℝ) (ha : 0 < a) (k : b * c = d) : a * (b / a * c) = d := by
  field_simp
  exact k

/-! ### R7. `ring` · closes an identity; it evaluates `↑2` and `^ (2 - 1)` by itself -/
example (x y : ℝ) : ((2 : ℕ) : ℝ) * x ^ (2 - 1) * y - 2 * y * x = 0 := by
  ring

/-! ## Zero derivative → constant -/

/-! ### R8. `is_const_of_deriv_eq_zero` · goal `f x = f y` → two goals about `f` -/
example (f : ℝ → ℝ) (x y : ℝ) (k1 : Differentiable ℝ f) (k2 : ∀ x, deriv f x = 0) : f x = f y := by
  refine is_const_of_deriv_eq_zero ?_ ?_ x y
  · exact k1
  · exact k2

/-! ### R9. `HasDerivAt.differentiableAt` · closes `DifferentiableAt ℝ f s`
`Differentiable ℝ f` means `∀ s, DifferentiableAt ℝ f s`, so `intro s` works on it. -/
example (f g : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (g s) s) : Differentiable ℝ f := by
  intro s
  exact (hf s).differentiableAt

/-! ### R10. `HasDerivAt.deriv` · `h.deriv : deriv f s = f'` · goal: `deriv f s` → its value -/
example (f : ℝ → ℝ) (f' s : ℝ) (P : ℝ → Prop) (h : HasDerivAt f f' s) (k : P f') : P (deriv f s) := by
  rw [h.deriv]
  exact k

/-! ## Algebra with two equations -/

/-- The sum of two readings at time `t`. Used by R11 only. -/
def Total (f g : ℝ → ℝ) (t : ℝ) : ℝ := f t + g t

/-! ### R11. `simp only [D] at h` · context: the name `D` in `h` → its body -/
example (f g : ℝ → ℝ) (t : ℝ) (G : Prop) (h : Total f g t = Total f g 0)
    (k : f t + g t = f 0 + g 0 → G) : G := by
  simp only [Total] at h
  exact k h

/-! ### R12. `linear_combination e₁ - c * e₂` · closes `L = R` when that combination of equations gives it -/
example (x y u v c : ℝ) (e₁ : c * x + y = u) (e₂ : x = v) : y = u - c * v := by
  linear_combination e₁ - c * e₂

/-! ## Inequalities -/

/-! ### R13. `mul_le_mul` · goal `a * c ≤ b * d` → four goals -/
example (a b c d : ℝ) (k1 : a ≤ b) (k2 : c ≤ d) (k3 : 0 ≤ c) (k4 : 0 ≤ b) : a * c ≤ b * d := by
  refine mul_le_mul ?_ ?_ ?_ ?_
  · exact k1
  · exact k2
  · exact k3
  · exact k4

/-! ### R14. `mul_pos` · goal `0 < a * b` → two goals -/
example (a b : ℝ) (k1 : 0 < a) (k2 : 0 < b) : 0 < a * b := by
  refine mul_pos ?_ ?_
  · exact k1
  · exact k2

/-! ### R15. `div_mul_eq_mul_div` · `a / b * c = a * c / b` · goal: the division moves outermost -/
example (a b c : ℝ) (P : ℝ → Prop) (k : P (a * c / b)) : P (a / b * c) := by
  rw [div_mul_eq_mul_div]
  exact k

/-! ### R16. `le_div_iff₀` · goal `x ≤ a / b` → `x * b ≤ a`, given `hb : 0 < b` -/
example (x a b : ℝ) (hb : 0 < b) (k : x * b ≤ a) : x ≤ a / b := by
  rw [le_div_iff₀ hb]
  exact k

/-! ### R17. `mul_le_mul_of_nonneg_right` with `sq_nonneg` · context gains `a * z ^ 2 ≤ b * z ^ 2` -/
example (a b z : ℝ) (G : Prop) (h : a ≤ b) (k : a * z ^ 2 ≤ b * z ^ 2 → G) : G := by
  have e := mul_le_mul_of_nonneg_right h (sq_nonneg z)
  exact k e

/-! ### R18. `linarith` · closes a linear `=`, `≤` or `<` that follows by adding up hypotheses
It may multiply a hypothesis by a number, but never by a variable or by another hypothesis. -/
example (a b c d : ℝ) (h₁ : a ≤ b) (h₂ : b + c = d) : a + c ≤ d := by
  linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The shape Lean gives a derivative, and `congr_deriv` to restate it (R2, R3, R5, R7)
The function may be written your own way: Lean unfolds `3 * f y ^ 2` and `(f ^ 2) y` to compare them. -/
example (f : ℝ → ℝ) (t : ℝ) (hf : HasDerivAt f 5 t) :
    HasDerivAt (fun y => 3 * f y ^ 2) (30 * f t) t := by
  have h := (hf.pow 2).const_mul 3
  refine h.congr_deriv ?_
  ring

/-! ### W2. Eliminating an unknown `m` that sits inside a square in one equation (R12)
In `e₁` the unknown appears as `9 * m ^ 2`, in `e₂` as `m ^ 2`, so subtract 9 times `e₂`. -/
example (m x u v : ℝ) (e₁ : (3 * m) ^ 2 + 10 * x = u) (e₂ : m ^ 2 + x = v) : x = u - 9 * v := by
  linear_combination e₁ - 9 * e₂

/-! ### W3. An upper bound with a ratio in it (R15, R16, R18) -/
example (x y a b : ℝ) (ha : 0 < a) (h : a * x ≤ b * y) : x ≤ b / a * y := by
  rw [div_mul_eq_mul_div]
  rw [le_div_iff₀ ha]
  linarith

end H233Guide
