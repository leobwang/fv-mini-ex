/- Guide for E147 (A serialization order rules out 2-cycles).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
A hypothesis `g` in an entry is only there to finish the example.
Part W: a worked combination on objects that are NOT the exercise's (a relation that shrinks a size).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E147Guide

/-- Four numbers in increasing order: a defined name whose body is `_ ∧ _ ∧ _`. -/
def InOrder (a b c d : ℕ) : Prop := a ≤ b ∧ b ≤ c ∧ c ≤ d

/-- Every `R`-step makes `size` smaller: a defined name whose body is `∀ x y, _ → _`. -/
def Shrinks {α : Type} (size : α → ℕ) (R : α → α → Prop) : Prop :=
  ∀ x y, R x y → size y < size x

/-! # Part R · Reference entries -/

/-! ## A defined name whose body is `∧` -/

/-! ### R1. `obtain ⟨h₁, h₂, h₃⟩ := h` · context: `h` → its three parts
`h` is stated with a defined name; `obtain` looks through it, so no `unfold` is needed. -/
example (a b c d : ℕ) (G : Prop) (g : a ≤ b → b ≤ c → c ≤ d → G) (h : InOrder a b c d) : G := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact g h₁ h₂ h₃

/-! ### R2. `refine ⟨?_, ?_, ?_⟩` · goal → three goals
The goal is stated with a defined name; `refine ⟨…⟩` looks through it as well. -/
example (a b c d : ℕ) (g₁ : a ≤ b) (g₂ : b ≤ c) (g₃ : c ≤ d) : InOrder a b c d := by
  refine ⟨?_, ?_, ?_⟩
  · exact g₁
  · exact g₂
  · exact g₃

/-! ## Turning a fact around -/

/-! ### R3. `exact h.symm` for `h : x ≠ y` (lemma `Ne.symm`) · closes the goal `y ≠ x` -/
example {α : Type} (x y : α) (h : x ≠ y) : y ≠ x := by
  exact h.symm

/-! ### R4. `exact h.symm` for `h : x = y` (lemma `Eq.symm`) · closes the goal `y = x` -/
example {α : Type} (x y : α) (h : x = y) : y = x := by
  exact h.symm

/-! ### R5. `exact h.symm` for `h : p ∨ q` (lemma `Or.symm`) · closes the goal `q ∨ p` -/
example (p q : Prop) (h : p ∨ q) : q ∨ p := by
  exact h.symm

/-! ## Refuting an existence claim -/

/-! ### R6. `rintro ⟨x, y, hp, hq⟩` · goal: `¬∃ …` → `False`; context gains the witnesses and facts
`¬ A` means `A → False`, so `rintro` introduces `A` and takes it apart in the same step. -/
example {α : Type} (P Q : α → α → Prop) (g : ∀ x y, P x y → Q x y → False) :
    ¬ ∃ x y, P x y ∧ Q x y := by
  rintro ⟨x, y, hp, hq⟩
  exact g x y hp hq

/-! ### R7. `have h₁ := h x y hxy` · context gains `h₁`, the conclusion of `h` for these arguments
`h` is stated with a defined name whose body is a `∀`. It can be applied like a function. -/
example {α : Type} (size : α → ℕ) (R : α → α → Prop) (x y : α) (G : Prop)
    (g : size y < size x → G) (h : Shrinks size R) (hxy : R x y) : G := by
  have h₁ := h x y hxy
  exact g h₁

/-! ### R8. `omega` · closes `False` when the linear facts over `ℕ` or `ℤ` in the context clash
Anything that is not linear arithmetic, such as `f x`, is one unknown number to it. -/
example {α : Type} (f : α → ℕ) (x y : α) (h₁ : f x + 2 ≤ f y) (h₂ : f y ≤ f x + 1) : False := by
  omega

/-! # Part W · Worked combination (not the exercise's objects) -/

/-! ### W1. When every step shrinks the size, no step starts at size 0: R6 → R7 → R8 -/
example {α : Type} (size : α → ℕ) (R : α → α → Prop) (h : Shrinks size R) :
    ¬ ∃ x y, R x y ∧ size x = 0 := by
  rintro ⟨x, y, hxy, h0⟩
  have h₁ := h x y hxy
  omega

end E147Guide
