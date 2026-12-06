/- Guide for E154 (Call minus put is a forward).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a price with a floor).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E154Guide

/-- A price `x` with a guaranteed floor `L`: you receive `x`, but never less than `L`. -/
def floored (L x : ℝ) : ℝ := max x L

/-! # Part R · Reference entries -/

/-! ## Unfolding and splitting -/

/-! ### R1. `unfold D` · goal: the defined name `D` → its body
`unfold D₁ D₂` unfolds several names in one step. -/
example (L x : ℝ) (P : ℝ → Prop) (h : P (max x L)) : P (floored L x) := by
  unfold floored
  exact h

/-! ### R2. `rcases le_total a b with h | h` · goal list: one goal → two; context gains `h`
`le_total a b : a ≤ b ∨ b ≤ a`. `rcases … with h | h` splits the `∨`: the first goal (case `inl`)
has `h : a ≤ b`, the second (case `inr`) has `h : b ≤ a`. -/
example {α : Type} [LinearOrder α] (a b : α) (P : Prop) (h₁ : a ≤ b → P) (h₂ : b ≤ a → P) :
    P := by
  rcases le_total a b with h | h
  · exact h₁ h
  · exact h₂ h

/-! ## Removing a `max` -/

/-! ### R3. `max_eq_left` · `b ≤ a → max a b = a`; `rw [max_eq_left hba]` · goal -/
example {α : Type} [LinearOrder α] (a b : α) (hba : b ≤ a) (P : α → Prop) (h : P a) :
    P (max a b) := by
  rw [max_eq_left hba]
  exact h

/-! ### R4. `max_eq_right` · `a ≤ b → max a b = b`; `rw [max_eq_right hab]` · goal -/
example {α : Type} [LinearOrder α] (a b : α) (hab : a ≤ b) (P : α → Prop) (h : P b) :
    P (max a b) := by
  rw [max_eq_right hab]
  exact h

/-! ### R5. `linarith` · closes a linear inequality that follows from the hypotheses
Inside a lemma argument, `(by linarith)` proves the lemma's side condition on the spot:
`rw [max_eq_left (by linarith)]`. -/
example (a b : ℝ) (h : a ≤ b) : 0 ≤ b - a := by
  linarith

/-! ## A `max` is at least each argument -/

/-! ### R6. `le_max_left` · `a ≤ max a b` · closes the goal -/
example {α : Type} [LinearOrder α] (a b : α) : a ≤ max a b := by
  exact le_max_left a b

/-! ### R7. `le_max_right` · `b ≤ max a b` · closes the goal -/
example {α : Type} [LinearOrder α] (a b : α) : b ≤ max a b := by
  exact le_max_right a b

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A floored price is the floor plus the excess over it: R1, R2, then in each case
R3/R4 with R5 for the side conditions, then `ring`. -/
example (L x : ℝ) : floored L x = L + max (x - L) 0 := by
  unfold floored
  rcases le_total x L with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_left (by linarith)]
    ring

/-! ### W2. A floored price is at least the price and at least the floor: R1, `constructor`,
then R6 and R7. -/
example (L x : ℝ) : x ≤ floored L x ∧ L ≤ floored L x := by
  unfold floored
  constructor
  · exact le_max_left x L
  · exact le_max_right x L

end E154Guide
