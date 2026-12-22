/- Guide for E164 (Utilization of a periodic task set).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: a worked combination on an object that is NOT the exercise's (a weighted score).
Assumed: Lean basics.
-/
import Mathlib

namespace E164Guide

/-! # Part R · Reference entries -/

/-! ### R1. `rw [d]` for a definition `d` · goal: `d` applied to its arguments → its body -/
def half (k : ℕ) : ℚ := (k : ℚ) / 2
example (k : ℕ) (P : ℚ → Prop) (h : P ((k : ℚ) / 2)) : P (half k) := by
  rw [half]
  exact h

/-! ### R2. `Fin.sum_univ_three` · goal: a sum over `Fin 3` → three terms -/
example {β : Type} [AddCommMonoid β] (f : Fin 3 → β) (P : β → Prop) (h : P (f 0 + f 1 + f 2)) :
    P (∑ i, f i) := by
  rw [Fin.sum_univ_three]
  exact h

/-! ### R3. `simp only [Matrix.cons_val]` · goal: an entry of a literal vector `![a, b, c]` → its value -/
example {α : Type} (a b c : α) (P : α → Prop) (h : P c) : P (![a, b, c] 2) := by
  simp only [Matrix.cons_val]
  exact h

/-! ### R4. `norm_num` · closes a goal made of numerals, fractions and casts of numerals included -/
example : ((1 : ℕ) : ℚ) / (2 : ℕ) + (3 : ℕ) / (4 : ℕ) = 5 / 4 := by
  norm_num

/-! # Part W · Worked combinations -/

/-! ### W1. The whole route on a weighted score: weights `w`, marks `x`, out of 10 -/
def score (w x : Fin 3 → ℕ) : ℚ := ∑ i, (w i : ℚ) * x i / 10
example : score ![2, 3, 5] ![4, 1, 6] = 41 / 10 := by
  rw [score]
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val]
  norm_num

end E164Guide
