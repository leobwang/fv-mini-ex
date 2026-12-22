/- Guide for E182 (A store changes only its own process's memory).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `g` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (the volume in each room, a table
with rows and columns).
Assumed: Lean basics (E001–E033).
-/
import Mathlib.Data.Int.Notation
import Mathlib.Logic.Function.Basic

namespace E182Guide

/-- Set the volume of one room to 0: a definition whose body is a `Function.update`. -/
def mute (volume : Nat → Nat) (room : Nat) : Nat → Nat := Function.update volume room 0

/-! # Part R · Reference entries -/

/-! ### R1. `rw [D]` · goal: the defined name `D`, applied to its arguments → its body -/
example (f : Nat → Nat) (r : Nat) (P : (Nat → Nat) → Prop) (g : P (Function.update f r 0)) :
    P (mute f r) := by
  rw [mute]
  exact g

/-! ### R2. `rw [Function.update_of_ne h]` · goal: the updated function at another input → the old value
In `h : b ≠ a`, the input being read (`b`) comes first and the updated input (`a`) second. -/
example {α β : Type} [DecidableEq α] (f : α → β) (a b : α) (v : β) (P : β → Prop) (g : P (f b))
    (h : b ≠ a) : P (Function.update f a v b) := by
  rw [Function.update_of_ne h]
  exact g

/-! ### R3. `rw [Function.update_self]` · goal: the updated function at the updated input → the new value -/
example {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) (P : β → Prop) (g : P v) :
    P (Function.update f a v a) := by
  rw [Function.update_self]
  exact g

/-! ### R4. `rw [Function.update_self]` with one more argument · goal: row `i` of the updated table → `r`
`Function.update t i r i j` means `(Function.update t i r i) j`. The column `j` stays where it is. -/
example {ι κ β : Type} [DecidableEq ι] (t : ι → κ → β) (i : ι) (r : κ → β) (j : κ) (P : β → Prop)
    (g : P (r j)) : P (Function.update t i r i j) := by
  rw [Function.update_self]
  exact g

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two concrete inputs: R1, then R2 with the inequality proved on the spot by `decide` -/
example (f : Nat → Nat) : mute f 3 5 = f 5 := by
  rw [mute]
  rw [Function.update_of_ne (by decide)]

/-! ### W2. An update inside an update, read in the same row but at another column: R4, then R2 -/
example {ι κ β : Type} [DecidableEq ι] [DecidableEq κ] (t : ι → κ → β) (i : ι) (j k : κ) (v : β)
    (h : k ≠ j) : Function.update t i (Function.update (t i) j v) i k = t i k := by
  rw [Function.update_self]
  rw [Function.update_of_ne h]

end E182Guide
