/- Guide for E143 (Cascaded selections merge into one).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
R2 and W1 use the toy language `Src` below, NOT the exercise's relational algebra.
Part W: a worked combination on objects that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

namespace E143Guide

/-- Toy expressions for sets of integers: a given set, "remove what `p` accepts", "common elements". -/
inductive Src
  | base (A : Set ℤ)
  | drop (p : ℤ → Bool) (e : Src)
  | both (e₁ e₂ : Src)

/-- The set of integers an expression stands for: one arm per constructor. -/
def den : Src → Set ℤ
  | .base A => A
  | .drop p e => {x | x ∈ den e ∧ p x = false}
  | .both e₁ e₂ => den e₁ ∩ den e₂

/-! # Part R · Reference entries -/

/-! ### R1. `ext x` (lemma `Set.ext`) · goal `A = B` → context gains `x`, goal is `x ∈ A ↔ x ∈ B` -/
example {α : Type} (A B : Set α) (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  ext x
  exact h x

/-! ### R2. `simp only [den]` · goal: `den` of a constructor → the right side of that arm
`den e` stays as it is when `e` is a variable: no arm applies yet. -/
example (p : ℤ → Bool) (e : Src) (P : Set ℤ → Prop) (h : P {x | x ∈ den e ∧ p x = false}) :
    P (den (.drop p e)) := by
  simp only [den]
  exact h

/-! ### R3. `Set.mem_setOf_eq` · goal: membership in `{x | q x}` → the condition `q a` -/
example {α : Type} (q : α → Prop) (a : α) (P : Prop → Prop) (h : P (q a)) : P (a ∈ {x | q x}) := by
  simp only [Set.mem_setOf_eq]
  exact h

/-! ### R4. `Bool.and_eq_true` · goal: `(a && b) = true` → `a = true ∧ b = true` -/
example (a b : Bool) (P : Prop → Prop) (h : P (a = true ∧ b = true)) : P ((a && b) = true) := by
  simp only [Bool.and_eq_true]
  exact h

/-! ### R5. `tauto` · closes a goal that is true by the logic of `∧ ∨ ¬ → ↔` alone
`A`, `B`, `C` can be any propositions, such as `x ∈ S` or `f x = true`; `tauto` does not look inside. -/
example (A B C : Prop) : A ∧ B ∧ C ↔ (C ∧ A) ∧ B := by
  tauto

/-! # Part W · Worked combination (not the exercise's objects) -/

/-! ### W1. Dropping from the common elements = dropping from one side first: R1, R2, R3, R5
`Set.mem_inter_iff : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B` is needed only here, because of the `∩`. -/
example (p : ℤ → Bool) (e₁ e₂ : Src) :
    den (.drop p (.both e₁ e₂)) = den (.both (.drop p e₁) e₂) := by
  ext x
  simp only [den]
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  tauto

end E143Guide
