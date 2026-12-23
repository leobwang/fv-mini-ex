/- Guide for H232 (An index-reduced pendulum keeps its length, and the rod does no work).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` and `G` stand for "the rest of your goal". A hypothesis `h` or `k` in an entry is only there to
finish the example; it shows what the goal or the context became.
Part W: worked combinations on functions and definitions that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

namespace H232Guide

/-! # Part R · Reference entries -/

/-! ## A function with derivative 0 is constant -/

/-! ### R1. `apply is_const_of_deriv_eq_zero` · goal `f a = f b` → two goals about every point -/
example (f : ℝ → ℝ) (a b : ℝ) (h1 : Differentiable ℝ f) (h2 : ∀ r, deriv f r = 0) : f a = f b := by
  apply is_const_of_deriv_eq_zero
  · exact h1
  · exact h2

/-! ### R2. `h.differentiableAt` · from `HasDerivAt f a t`: `f` is differentiable at `t`
`Differentiable ℝ f` is `∀ t, DifferentiableAt ℝ f t`, so `intro t` starts its proof. -/
example (f : ℝ → ℝ) (a : ℝ → ℝ) (h : ∀ t, HasDerivAt f (a t) t) : Differentiable ℝ f := by
  intro t
  exact (h t).differentiableAt

/-! ### R3. `h.deriv` · from `HasDerivAt f a t`: the equation `deriv f t = a` -/
example (f : ℝ → ℝ) (a t : ℝ) (P : ℝ → Prop) (h : HasDerivAt f a t) (k : P a) : P (deriv f t) := by
  rw [h.deriv]
  exact k

/-! ## Building a derivative -/

/-! ### R4. A field of a structure: `hs.up t` · context gains the fact that the field states -/
structure Clock (p : ℝ → ℝ) : Prop where
  up : ∀ t, HasDerivAt p 1 t
  start : p 0 = 0
example (p : ℝ → ℝ) (t : ℝ) (G : Prop) (hs : Clock p) (k : HasDerivAt p 1 t → G) : G := by
  have h := hs.up t
  exact k h

/-! ### R5. `hf.mul hg` · context gains the derivative of a product -/
example (f k : ℝ → ℝ) (a b t : ℝ) (G : Prop) (hf : HasDerivAt f a t) (hk : HasDerivAt k b t)
    (e : HasDerivAt (f * k) (a * k t + f t * b) t → G) : G := by
  have h := hf.mul hk
  exact e h

/-! ### R6. `hf.add hg` · context gains the derivative of a sum -/
example (f k : ℝ → ℝ) (a b t : ℝ) (G : Prop) (hf : HasDerivAt f a t) (hk : HasDerivAt k b t)
    (e : HasDerivAt (f + k) (a + b) t → G) : G := by
  have h := hf.add hk
  exact e h

/-! ### R11. `hf.pow 2` · context gains the derivative of a square -/
example (f : ℝ → ℝ) (a t : ℝ) (G : Prop) (hf : HasDerivAt f a t)
    (e : HasDerivAt (f ^ 2) ((2 : ℕ) * f t ^ (2 - 1) * a) t → G) : G := by
  have h := hf.pow 2
  exact e h

/-! ### R12. `hf.div_const c` · context gains the derivative of `f / c` -/
example (f : ℝ → ℝ) (a c t : ℝ) (G : Prop) (hf : HasDerivAt f a t)
    (e : HasDerivAt (fun x => f x / c) (a / c) t → G) : G := by
  have h := hf.div_const c
  exact e h

/-! ### R13. `hf.const_mul c` · context gains the derivative of `c * f` -/
example (f : ℝ → ℝ) (a c t : ℝ) (G : Prop) (hf : HasDerivAt f a t)
    (e : HasDerivAt (fun y => c * f y) (c * a) t → G) : G := by
  have h := hf.const_mul c
  exact e h

/-! ## Comparing two derivatives -/

/-! ### R7. `refine h.congr_deriv ?_` · goal: a derivative → an equation between derivatives -/
example (f : ℝ → ℝ) (a b t : ℝ) (h : HasDerivAt f a t) (k : a = b) : HasDerivAt f b t := by
  refine h.congr_deriv ?_
  exact k

/-! ### R8. `simp only [mean]` · goal: a defined name → its body -/
noncomputable def mean (f : ℝ → ℝ) (t : ℝ) : ℝ := (f t + f 0) / 2
example (f : ℝ → ℝ) (t : ℝ) (P : ℝ → Prop) (k : P ((f t + f 0) / 2)) : P (mean f t) := by
  simp only [mean]
  exact k

/-! ### R9. `field_simp` · goal: an equation with `/` → one without, using `hc : c ≠ 0` -/
example (a b c : ℝ) (hc : c ≠ 0) (k : a = c * b) : a / c = b := by
  field_simp
  exact k

/-! ### R10. `ring` · closes an identity of commutative rings; anything else in it is an unknown -/
example (f : ℝ → ℝ) (a t : ℝ) : (2 : ℕ) * f t ^ (2 - 1) * a = a * f t + f t * a := by
  ring

/-! ## Assembling -/

/-! ### R14. `h.trans h'` · joins `a = b` and `b = c` to `a = c` · closes the goal -/
example (a b c : ℝ) (h : a = b) (h' : b = c) : a = c := by
  exact h.trans h'

/-! ### R15. `refine ⟨fun t => ?_, hB, fun t => ?_⟩` · goal → goals for the first and third part -/
example (A B C : ℝ → Prop) (hA : ∀ t, A t) (hB : ∀ t, B t) (hC : ∀ t, C t) :
    (∀ t, A t) ∧ (∀ t, B t) ∧ (∀ t, C t) := by
  refine ⟨fun t => ?_, hB, fun t => ?_⟩
  · exact hA t
  · exact hC t

/-! ### R16. `rw [hc s]`, `rw [mul_zero]` · goal: a factor known to be 0 removes the product -/
example (c : ℝ → ℝ) (a s : ℝ) (P : ℝ → Prop) (hc : ∀ s, c s = 0) (k : P 0) : P (a * c s) := by
  rw [hc s]
  rw [mul_zero]
  exact k

/-! # Part W · Worked combinations (not the exercise's functions) -/

/-! ### W1. A derivative in the form you want: R11, R13, then R7 and R10 -/
example (f : ℝ → ℝ) (a t : ℝ) (hf : HasDerivAt f a t) :
    HasDerivAt (fun r => 5 * f r ^ 2) (10 * a * f t) t := by
  have h := (hf.pow 2).const_mul 5
  refine h.congr_deriv ?_
  ring

/-! ### W2. A quotient behind a name: R8, then R9. `field_simp` needs `hq` in the context -/
noncomputable def share (p q : ℝ → ℝ) (t : ℝ) : ℝ := (1 - p t) / (p t + q t)
example (p q : ℝ → ℝ) (hq : ∀ t, p t + q t ≠ 0) (t : ℝ) :
    p t * share p q t + q t * share p q t = 1 - p t := by
  have hqt := hq t
  simp only [share]
  field_simp

/-! ### W3. A derivative that is 0 only because of another fact: R7, then `rw` with that fact -/
example (f c : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (3 * c s) s) (hc : ∀ s, c s = 0) :
    ∀ s, HasDerivAt f 0 s := by
  intro s
  refine (hf s).congr_deriv ?_
  rw [hc s]
  rw [mul_zero]

end H232Guide
