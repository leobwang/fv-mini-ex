/- Guide for E187 (One Bellman backup on a two-state docking MDP).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

namespace E187Guide

/-- A small structure with a table and a number, to practise on. -/
structure Machine where
  cost : Fin 2 → Fin 2 → ℝ
  rate : ℝ

def score (m : Machine) (i j : Fin 2) : ℝ := m.cost i j + m.rate

noncomputable def toy : Machine where
  cost := ![![5, 6], ![7, 8]]
  rate := 1/3

/-! # Part R · Reference entries -/

/-! ## Unfolding and sums -/

/-! ### R1. Unfold a function: `simp only [f]` · goal: `f` applied to its arguments → its body -/
example (m : Machine) (i j : Fin 2) (P : ℝ → Prop) (h : P (m.cost i j + m.rate)) : P (score m i j) := by
  simp only [score]
  exact h

/-! ### R2. `Fin.sum_univ_two` · goal: a sum over `Fin 2` → two terms -/
example {β : Type} [AddCommMonoid β] (f : Fin 2 → β) (P : β → Prop) (h : P (f 0 + f 1)) :
    P (∑ i, f i) := by
  rw [Fin.sum_univ_two]
  exact h

/-! ## Reading numbers out of a concrete structure -/

/-! ### R3. Unfold a structure value: `simp only [c]` · goal: a field `c.x` → the value given for `x` -/
example (P : ℝ → Prop) (h : P (1/3)) : P toy.rate := by
  simp only [toy]
  exact h

/-! ### R4. Entry of a table `![![…], ![…]] i j`: `simp` (`Matrix.cons_val_…`) · goal
The first index picks the row, the second one the entry in it, both counted from 0. -/
example {α : Type} (a b c d : α) (P : α → Prop) (h : P b) : P (![![a, b], ![c, d]] 0 1) := by
  simp
  exact h

/-! ## Maximum over a finite type -/

/-! ### R5. `simp [Fin.univ_succ]` · goal: the maximum of `f` over `Fin 2` → `max (f 0) (f 1)`
`Fin.univ_succ` writes `Finset.univ : Finset (Fin (n + 1))` as `0` together with the successors. `simp`
then evaluates `Finset.sup'` on that explicit set. -/
example (f : Fin 2 → ℝ) (P : ℝ → Prop) (h : P (max (f 0) (f 1))) :
    P (Finset.univ.sup' Finset.univ_nonempty f) := by
  simp [Fin.univ_succ]
  exact h

/-! ## Closing -/

/-! ### R6. `norm_num [c]` · unfolds the listed names, looks up entries (R3, R4), closes the arithmetic
It evaluates a `max` of numerals too. -/
example : toy.cost 0 1 * toy.rate = 2 := by
  norm_num [toy]

example : max (3 : ℝ) (-1 + 1/3 * 15) = 4 := by
  norm_num

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A discounted average: R2, then R6. The weights are 1/3 and 2/3, the values 6 and 9. -/
noncomputable def w : Fin 2 → ℝ := ![1/3, 2/3]
def x : Fin 2 → ℝ := ![6, 9]
example : 5 + 1/2 * ∑ i, w i * x i = 9 := by
  rw [Fin.sum_univ_two]
  norm_num [w, x]

/-! ### W2. The largest entry of a table: R5, then R6 -/
def prize : Fin 2 → ℝ := ![3, 7]
example : Finset.univ.sup' Finset.univ_nonempty prize = 7 := by
  simp [Fin.univ_succ]
  norm_num [prize]

end E187Guide
