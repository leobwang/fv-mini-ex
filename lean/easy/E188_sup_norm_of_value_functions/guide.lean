/- Guide for E188 (The sup norm on value functions).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A hypothesis
`h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on one concrete vector, not on the exercise's value functions.
Assumed: Lean basics.
-/
import Mathlib

namespace E188Guide

/-! # Part R · Reference entries -/

/-! ## Rewriting one entry -/

/-! ### R1. `Real.norm_eq_abs` · `‖x‖ = |x|` for a real `x` · goal; `←` goes from `|x|` to `‖x‖` -/
example (x : ℝ) (P : ℝ → Prop) (h : P |x|) : P ‖x‖ := by
  rw [Real.norm_eq_abs]
  exact h

example (x : ℝ) (P : ℝ → Prop) (h : P ‖x‖) : P |x| := by
  rw [← Real.norm_eq_abs]
  exact h

/-! ### R2. `← Pi.sub_apply` · `(f - g) i = f i - g i`, right to left · goal: two entries → one entry of `f - g` -/
example {ι α : Type} [Sub α] (f g : ι → α) (i : ι) (P : α → Prop) (h : P ((f - g) i)) :
    P (f i - g i) := by
  rw [← Pi.sub_apply]
  exact h

/-! ## The sup norm -/

/-! ### R3. `norm_le_pi_norm f i` · `‖f i‖ ≤ ‖f‖` · context: adds the bound at the index `i`
`exact norm_le_pi_norm f i` closes a goal of exactly this form. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (i : ι) (Q : Prop) (hQ : ‖f i‖ ≤ ‖f‖ → Q) : Q := by
  have h := norm_le_pi_norm f i
  exact hQ h

/-! ### R4. `pi_norm_le_iff_of_nonneg hr` · `‖f‖ ≤ r ↔ ∀ i, ‖f i‖ ≤ r`, given `hr : 0 ≤ r` · goal -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i, ‖f i‖ ≤ r) : ‖f‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  exact h

/-! # Part W · Worked combinations: the sup norm of `(2, -3)` is 3, not the Euclidean `√13` -/

/-! ### W1. Upper bound: R4, then one goal per index -/
example : ‖(![2, -3] : Fin 2 → ℝ)‖ ≤ 3 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · norm_num
  · norm_num

/-! ### W2. Lower bound: R3 at the index 1, then R1 in the hypothesis -/
example : 3 ≤ ‖(![2, -3] : Fin 2 → ℝ)‖ := by
  have h := norm_le_pi_norm (![2, -3] : Fin 2 → ℝ) 1
  rw [Real.norm_eq_abs] at h
  norm_num at h
  exact h

/-! ### W3. Why R4 needs `0 ≤ r`: with no indices, "every entry is at most -1" holds, but the norm is 0 -/
example (f : Fin 0 → ℝ) : (∀ i, ‖f i‖ ≤ -1) ∧ ¬ ‖f‖ ≤ -1 := by
  constructor
  · intro i
    exact i.elim0
  · have h := norm_nonneg f
    linarith

end E188Guide
