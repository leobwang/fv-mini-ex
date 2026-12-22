/- Guide for E157 (A uniform shuffle of three cards).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: a worked combination on an object that is NOT the exercise's (permutations of `Bool`).
Assumed: Lean basics.
-/
import Mathlib

namespace E157Guide

/-! # Part R · Reference entries -/

/-! ### R1. `PMF.uniformOfFintype_apply` · goal: the uniform PMF at `a` → `(card α)⁻¹` -/
example {α : Type} [Fintype α] [Nonempty α] (a : α) (P : ENNReal → Prop)
    (h : P (Fintype.card α : ENNReal)⁻¹) : P (PMF.uniformOfFintype α a) := by
  rw [PMF.uniformOfFintype_apply]
  exact h

/-! ### R2. `Fintype.card_perm` · goal: the number of permutations of `α` → `(card α)!` -/
example {α : Type} [DecidableEq α] [Fintype α] (P : ℕ → Prop) (h : P (Fintype.card α).factorial) :
    P (Fintype.card (Equiv.Perm α)) := by
  rw [Fintype.card_perm]
  exact h

/-! ### R3. `Fintype.card_fin` · goal: `Fintype.card (Fin n)` → `n` -/
example (n : ℕ) (P : ℕ → Prop) (h : P n) : P (Fintype.card (Fin n)) := by
  rw [Fintype.card_fin]
  exact h

/-! ### R4. `norm_num` · closes a goal made of numerals, factorials and casts of numerals included -/
example : ((Nat.factorial 4 : ℕ) : ENNReal)⁻¹ = 1 / 24 := by
  norm_num

/-! # Part W · Worked combinations -/

/-! ### W1. The whole route on `Bool`, which has two permutations: the identity and the swap
`Fintype.card_bool : Fintype.card Bool = 2` plays the part of R3. -/
example (τ : Equiv.Perm Bool) : PMF.uniformOfFintype (Equiv.Perm Bool) τ = 1 / 2 := by
  rw [PMF.uniformOfFintype_apply]
  rw [Fintype.card_perm]
  rw [Fintype.card_bool]
  norm_num

end E157Guide
