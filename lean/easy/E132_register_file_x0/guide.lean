/- Guide for E132 (Register file with hardwired x0).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `g` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (the larger of two numbers, two
updates in a row).
Assumed: Lean basics (E001–E033).
-/
import Mathlib.Logic.Function.Basic

namespace E132Guide

/-- The larger of two numbers: a definition whose body is an `if`. -/
def larger (a b : Nat) : Nat := if a ≤ b then b else a

/-! # Part R · Reference entries -/

/-! ## Unfolding a definition and choosing a branch of its `if` -/

/-! ### R1. `rw [D]` · goal: the defined name `D`, applied to its arguments → its body -/
example (a b : Nat) (P : Nat → Prop) (g : P (if a ≤ b then b else a)) : P (larger a b) := by
  rw [larger]
  exact g

/-! ### R2. `rw [if_pos h]` for `h : c` · goal: `if c then x else y` → `x` -/
example {α : Type} (c : Prop) [Decidable c] (x y : α) (P : α → Prop) (g : P x) (h : c) :
    P (if c then x else y) := by
  rw [if_pos h]
  exact g

/-! ### R3. `rw [if_neg h]` for `h : ¬c` · goal: `if c then x else y` → `y`
`a ≠ b` is notation for `¬(a = b)`, so `h : a ≠ b` also works when the condition is `a = b`. -/
example {α : Type} (c : Prop) [Decidable c] (x y : α) (P : α → Prop) (g : P y) (h : ¬c) :
    P (if c then x else y) := by
  rw [if_neg h]
  exact g

/-! ## Reading an updated function -/

/-! ### R4. `rw [Function.update_self]` · goal: the updated function at the updated input → the new value -/
example {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) (P : β → Prop) (g : P v) :
    P (Function.update f a v a) := by
  rw [Function.update_self]
  exact g

/-! ## When the condition is unknown -/

/-! ### R5. `by_cases h : c` · goal → the same goal twice; context gains `h : c`, then `h : ¬c` -/
example (c G : Prop) (g₁ : c → G) (g₂ : ¬c → G) : G := by
  by_cases h : c
  · exact g₁ h
  · exact g₂ h

/-! ### R6. `rw [Function.update_of_ne h]` · goal: the updated function at another input → the old value
In `h : b ≠ a`, the input being read (`b`) comes first and the updated input (`a`) second. -/
example {α β : Type} [DecidableEq α] (f : α → β) (a b : α) (v : β) (P : β → Prop) (g : P (f b))
    (h : b ≠ a) : P (Function.update f a v b) := by
  rw [Function.update_of_ne h]
  exact g

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A definition with an `if` whose condition is unknown: R1 → R5, then R2 or R3 -/
example (a b : Nat) : larger a b ≤ a + b := by
  rw [larger]
  by_cases h : a ≤ b
  · rw [if_pos h]
    exact Nat.le_add_left b a
  · rw [if_neg h]
    exact Nat.le_add_right a b

/-! ### W2. Two updates in a row, reading the input updated first: R6, then R4 -/
example {α β : Type} [DecidableEq α] (f : α → β) (a b : α) (v w : β) (h : a ≠ b) :
    Function.update (Function.update f a v) b w a = v := by
  rw [Function.update_of_ne h]
  rw [Function.update_self]

end E132Guide
