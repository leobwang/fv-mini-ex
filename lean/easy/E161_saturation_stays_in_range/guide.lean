/- Guide for E161 (Saturation keeps a command in range).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a limit on one side only).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E161Guide

/-! # Part R · Reference entries -/

/-! ## Making the definitions visible -/

/-- The guide's own definition: a price `x` limited from above by `cap`. -/
def capped (cap x : ℝ) : ℝ := min cap x

/-! ### R1. `unfold D` · goal: the defined name `D` → its body, with the arguments filled in -/
example (cap x : ℝ) (P : ℝ → Prop) (h : P (min cap x)) : P (capped cap x) := by
  unfold capped
  exact h

/-! ### R2. `rw [Set.mem_Icc]` · goal: membership in a closed interval → two inequalities -/
example {α : Type} [Preorder α] (a b x : α) (h : a ≤ x ∧ x ≤ b) : x ∈ Set.Icc a b := by
  rw [Set.mem_Icc]
  exact h

/-! ## Bounding a `max` or a `min` -/

/-! ### R3. `exact le_max_left a b` · closes `a ≤ max a b` -/
example {α : Type} [LinearOrder α] (a b : α) : a ≤ max a b := by
  exact le_max_left a b

/-! ### R4. `apply max_le` · `a ≤ c → b ≤ c → max a b ≤ c` · goal → one goal per argument -/
example {α : Type} [LinearOrder α] (a b c : α) (hac : a ≤ c) (hbc : b ≤ c) : max a b ≤ c := by
  apply max_le
  · exact hac
  · exact hbc

/-! ### R5. `exact min_le_left a b` · closes `min a b ≤ a` -/
example {α : Type} [LinearOrder α] (a b : α) : min a b ≤ a := by
  exact min_le_left a b

/-! ## Using a membership hypothesis -/

/-! ### R6. `rw [Set.mem_Icc] at hx` · context: `hx` becomes two inequalities; goal unchanged -/
example {α : Type} [Preorder α] (a b x : α) (G : Prop) (g : a ≤ x ∧ x ≤ b → G)
    (hx : x ∈ Set.Icc a b) : G := by
  rw [Set.mem_Icc] at hx
  exact g hx

/-! ### R7. `obtain ⟨h₁, h₂⟩ := h` · context: `h : A ∧ B` → `h₁ : A` and `h₂ : B` -/
example (A B G : Prop) (g : A → B → G) (h : A ∧ B) : G := by
  obtain ⟨h₁, h₂⟩ := h
  exact g h₁ h₂

/-! ## Removing a `min` or a `max` -/

/-! ### R8. `rw [min_eq_right hba]` · `b ≤ a → min a b = b` · goal: `min a b` → `b` -/
example {α : Type} [LinearOrder α] (a b : α) (hba : b ≤ a) (P : α → Prop) (h : P b) :
    P (min a b) := by
  rw [min_eq_right hba]
  exact h

/-! ### R9. `rw [max_eq_right hab]` · `a ≤ b → max a b = b` · goal: `max a b` → `b` -/
example {α : Type} [LinearOrder α] (a b : α) (hab : a ≤ b) (P : α → Prop) (h : P b) :
    P (max a b) := by
  rw [max_eq_right hab]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A `max` alone lands in an interval: R2, `constructor`, R3, R4 -/
example (a b x : ℝ) (hab : a ≤ b) (hxb : x ≤ b) : max a x ∈ Set.Icc a b := by
  rw [Set.mem_Icc]
  constructor
  · exact le_max_left a x
  · apply max_le
    · exact hab
    · exact hxb

/-! ### W2. A price already below the cap is unchanged: R6, R7, R1, R8 -/
example (cap x : ℝ) (hx : x ∈ Set.Icc 0 cap) : capped cap x = x := by
  rw [Set.mem_Icc] at hx
  obtain ⟨h₁, h₂⟩ := hx
  unfold capped
  rw [min_eq_right h₂]

end E161Guide
