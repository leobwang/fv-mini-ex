/- Guide for M373 (Velocity kinematics and singularities of a planar 2R arm).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. In a step that
adds a hypothesis, the goal is an arbitrary `G`, and `g` only finishes the example.
Part W: worked combinations on objects that are NOT the exercise's (a cart with one link, polar coordinates).
Assumed: Lean basics.
-/
import Mathlib

open Matrix

namespace M373Guide

/-! # Part R · Reference entries -/

/-! ## Building a derivative -/

/-! ### R1. `have h := e` · context gains `h`, whose type Lean reads off `e`; goal unchanged -/
example (T G : Prop) (e : T) (g : T → G) : G := by
  have h := e
  exact g h

/-! ### R2. `HasDerivAt.add` · context gains the derivative of a sum
The new function is printed `f + g`, not `fun s => f s + g s` (R7). -/
example (f g : ℝ → ℝ) (a b t : ℝ) (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) (G : Prop)
    (k : HasDerivAt (f + g) (a + b) t → G) : G := by
  have h := hf.add hg
  exact k h

/-! ### R3. `HasDerivAt.cos` · context gains the derivative of `cos ∘ f` (chain rule) -/
example (f : ℝ → ℝ) (a t : ℝ) (hf : HasDerivAt f a t) (G : Prop)
    (k : HasDerivAt (fun x => Real.cos (f x)) (-Real.sin (f t) * a) t → G) : G := by
  have h := hf.cos
  exact k h

/-! ### R4. `HasDerivAt.const_mul c` · context gains the derivative of `c * f` -/
example (c : ℝ) (f : ℝ → ℝ) (a t : ℝ) (hf : HasDerivAt f a t) (G : Prop)
    (k : HasDerivAt (fun y => c * f y) (c * a) t → G) : G := by
  have h := hf.const_mul c
  exact k h

/-! ### R5. `HasDerivAt.sin` · context gains the derivative of `sin ∘ f` (chain rule) -/
example (f : ℝ → ℝ) (a t : ℝ) (hf : HasDerivAt f a t) (G : Prop)
    (k : HasDerivAt (fun x => Real.sin (f x)) (Real.cos (f t) * a) t → G) : G := by
  have h := hf.sin
  exact k h

/-! ### R6. `refine h.congr_deriv ?_` · goal: a derivative claim → an equation between two numbers
`h` proves the claim for the same function with another formula `a` for the derivative. -/
example (f : ℝ → ℝ) (a b t : ℝ) (h : HasDerivAt f a t) (hab : a = b) : HasDerivAt f b t := by
  refine h.congr_deriv ?_
  exact hab

/-! ## Evaluating, then finishing with algebra -/

/-! ### R7. `Pi.add_apply` · goal: the sum of two functions at a point → the sum of the values
`simp` applies it by itself; `ring` does not. -/
example (f g : ℝ → ℝ) (t : ℝ) (P : ℝ → Prop) (h : P (f t + g t)) : P ((f + g) t) := by
  rw [Pi.add_apply]
  exact h

/-! ### R8. `simp [N]` · goal: an entry of a named matrix → the number at that place -/
def N (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, 2; 3, a + 1]
example (a : ℝ) (P : ℝ → Prop) (h : P 3) : P (N a 1 0) := by
  simp [N]
  exact h

/-! ### R9. `ring` · closes an identity of commutative rings; `Real.sin a` is just an unknown to it -/
example (r a w : ℝ) : r * (-Real.sin a * w) = -r * Real.sin a * w := by
  ring

/-! ## Determinants and trigonometry -/

/-! ### R10. `Matrix.det_fin_two_of` · goal: determinant of a 2×2 literal → `a * d - b * c` -/
example (a b c d : ℝ) (P : ℝ → Prop) (h : P (a * d - b * c)) : P (!![a, b; c, d].det) := by
  rw [det_fin_two_of]
  exact h

/-! ### R11. `Real.sin_add` · goal: sine of a sum → products of sines and cosines -/
example (x y : ℝ) (P : ℝ → Prop) (h : P (Real.sin x * Real.cos y + Real.cos x * Real.sin y)) :
    P (Real.sin (x + y)) := by
  rw [Real.sin_add]
  exact h

/-! ### R12. `Real.cos_add` · goal: cosine of a sum → products of sines and cosines -/
example (x y : ℝ) (P : ℝ → Prop) (h : P (Real.cos x * Real.cos y - Real.sin x * Real.sin y)) :
    P (Real.cos (x + y)) := by
  rw [Real.cos_add]
  exact h

/-! ### R13. `Real.sin_sq_add_cos_sq x` · the Pythagorean identity, as a term to pass on -/
example (x : ℝ) (G : Prop) (g : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 → G) : G := by
  have h := Real.sin_sq_add_cos_sq x
  exact g h

/-! ### R14. `linear_combination c * h` · closes `u = v` when `u - v` is `c * (left of h - right of h)`
`ring` does that last check. The multiple `c` is yours to find (W3). -/
example (u p q c : ℝ) (h : p = q) : u + c * p = u + c * q := by
  linear_combination c * h

/-! ## When a product is zero -/

/-! ### R15. `mul_eq_zero` · goal: a product is zero → one of its two factors is zero -/
example (a b : ℝ) (P : Prop → Prop) (h : P (a = 0 ∨ b = 0)) : P (a * b = 0) := by
  rw [mul_eq_zero]
  exact h

/-! ### R16. `or_iff_right hA` · goal: `A ∨ B` → `B`, given `hA : ¬A` -/
example (A B : Prop) (hA : ¬A) (P : Prop → Prop) (h : P B) : P (A ∨ B) := by
  rw [or_iff_right hA]
  exact h

/-! ### R17. `mul_pos`, then `.ne'` · context gains positivity of a product, then that it is not zero
`h.ne'` turns `h : 0 < c` into `c ≠ 0`; plain `h.ne` would give `0 ≠ c`. -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (G : Prop) (g : a * b ≠ 0 → G) : G := by
  have h := mul_pos ha hb
  have h' := h.ne'
  exact g h'

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A derivative from the inside out, then R6: one link on a moving cart
`cart r p φ` is a pair, and the goal speaks about its first component. R6 sees through the definition. -/
noncomputable def cart (r p φ : ℝ) : ℝ × ℝ := (p + r * Real.cos φ, r * Real.sin φ)
example (r v w t : ℝ) (p φ : ℝ → ℝ) (hp : HasDerivAt p v t) (hφ : HasDerivAt φ w t) :
    HasDerivAt (fun s => (cart r (p s) (φ s)).1) (v - r * w * Real.sin (φ t)) t := by
  have h := hp.add (hφ.cos.const_mul r)
  refine h.congr_deriv ?_
  ring

/-! ### W2. A sum of functions inside a cosine: `ring` needs R7 first -/
example (f g : ℝ → ℝ) (a b t : ℝ) (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s => Real.cos (f s + g s)) (-(a + b) * Real.sin (f t + g t)) t := by
  refine (hf.add hg).cos.congr_deriv ?_
  fail_if_success ring1
  rw [Pi.add_apply]
  ring

/-! ### W3. Finding the multiple for `linear_combination`
Left minus right is `r * cos² + r * sin² - r = r * (sin² + cos² - 1)`, so the multiple is `r`. -/
noncomputable def polar (r a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos a, -r * Real.sin a; Real.sin a, r * Real.cos a]
example (r a : ℝ) : (polar r a).det = r := by
  rw [polar, det_fin_two_of]
  linear_combination r * Real.sin_sq_add_cos_sq a

/-! With an angle sum: expand first (R11, R12). The multiple is what stands next to `sin² x + cos² x`. -/
example (x y : ℝ) : Real.cos (x + y) * Real.cos x + Real.sin (x + y) * Real.sin x = Real.cos y := by
  rw [Real.cos_add, Real.sin_add]
  linear_combination Real.cos y * Real.sin_sq_add_cos_sq x

/-! ### W4. R15 and R16 in one `rw`, with the side fact given in place; `rw` closes `B ↔ B` itself -/
example (k x : ℝ) (hk : 0 < k) : k * (x - 1) = 0 ↔ x - 1 = 0 := by
  rw [mul_eq_zero]
  rw [or_iff_right hk.ne']

end M373Guide
