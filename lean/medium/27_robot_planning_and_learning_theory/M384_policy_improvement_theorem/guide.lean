/- Guide for M384 (The policy improvement theorem).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` (or `g`) in an entry is only there to finish the example; it shows what the state became.
Part W: worked combinations on objects that are NOT the exercise's (plain functions and weights).
Assumed: Lean basics.
-/
import Mathlib

namespace M384Guide

/-! # Part R · Reference entries -/

/-! ## From functions to one index -/

/-! ### R1. `intro i` on `f ≤ g` · context gains `i`; goal: the inequality at `i`
For functions, `f ≤ g` means `∀ i, f i ≤ g i` by definition. -/
example {ι : Type} (f g : ι → ℝ) (h : ∀ i, f i ≤ g i) : f ≤ g := by
  intro i
  exact h i

/-! ### R2. `have : Nonempty ι := ⟨i⟩` · context gains the instance; goal unchanged -/
example {ι : Type} (i : ι) (G : Prop) (g : Nonempty ι → G) : G := by
  have : Nonempty ι := ⟨i⟩
  exact g this

/-! ### R3. `Finite.exists_min` · context gains an index `m` where `f` is smallest -/
example {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (G : Prop)
    (g : ∀ m, (∀ i, f m ≤ f i) → G) : G := by
  obtain ⟨m, hm⟩ := Finite.exists_min f
  exact g m hm

/-! ## Using an equation between functions -/

/-! ### R4. `congrFun e i` · context gains: the equation `f = g` at the index `i` -/
example {ι : Type} (f g : ι → ℝ) (e : f = g) (i : ι) (G : Prop) (k : f i = g i → G) : G := by
  have h := congrFun e i
  exact k h

/-! ### R5. `have h : T := e` with `T` written out · context gains the unfolded statement
Lean accepts `e` when its statement equals `T` after unfolding definitions. No `unfold` is needed. -/
def cube (f : ℕ → ℝ) : ℕ → ℝ := fun i => f i * f i * f i
example (f : ℕ → ℝ) (i : ℕ) (e : cube f i = 8) (G : Prop) (g : f i * f i * f i = 8 → G) : G := by
  have h : f i * f i * f i = 8 := e
  exact g h

/-! ### R6. `e.symm.trans_le h` · context gains `b ≤ c`, from `e : a = b` and `h : a ≤ c` -/
example (a b c : ℝ) (e : a = b) (h : a ≤ c) (G : Prop) (g : b ≤ c → G) : G := by
  have h' := e.symm.trans_le h
  exact g h'

/-! ## Weighted sums -/

/-! ### R7. `calc` with `?_` · goal: one inequality → one goal per link of the chain -/
example (a b c d : ℝ) (h1 : a = b) (h2 : b ≤ c) (h3 : c = d) : a ≤ d := by
  calc a = b := ?_
    _ ≤ c := ?_
    _ = d := ?_
  exacts [h1, h2, h3]

/-! ### R8. `Finset.sum_mul` · `(∑ i, w i) * c = ∑ i, w i * c`; right to left pulls `c` out -/
example {ι : Type} [Fintype ι] (w : ι → ℝ) (c : ℝ) (P : ℝ → Prop) (h : P ((∑ i, w i) * c)) :
    P (∑ i, w i * c) := by
  rw [← Finset.sum_mul]
  exact h

/-! ### R9. `Finset.sum_le_sum` · goal: an inequality of sums → one inequality per term -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (h : ∀ i, f i ≤ g i) : ∑ i, f i ≤ ∑ i, g i := by
  refine Finset.sum_le_sum fun i _ => ?_
  exact h i

/-! ### R10. `mul_le_mul_of_nonneg_left` · goal: cancel a common nonnegative left factor -/
example (a b c : ℝ) (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact h

/-! ### R11. `mul_sub`, `Finset.sum_sub_distrib` · goal: split a weighted sum of differences -/
example {ι : Type} [Fintype ι] (w f g : ι → ℝ) (P : ℝ → Prop)
    (h : P (∑ i, w i * f i - ∑ i, w i * g i)) : P (∑ i, w i * (f i - g i)) := by
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib]
  exact h

/-! ## Inequalities between numbers -/

/-! ### R12. `mul_le_mul_of_nonneg_left h hc` as a term · context gains: `h` multiplied by `c` -/
example (a b c : ℝ) (hc : 0 ≤ c) (h : a ≤ b) (G : Prop) (g : c * a ≤ c * b → G) : G := by
  have h' := mul_le_mul_of_nonneg_left h hc
  exact g h'

/-! ### R13. `linarith` · closes a linear inequality that follows from the context
It multiplies out first, then treats each product such as `c * p` as one unknown. -/
example (c p q r x y : ℝ) (h1 : x = r + c * p) (h2 : y ≤ r + c * q) : c * (p - q) ≤ x - y := by
  linarith

/-! ### R14. `nlinarith [h]` · closes an inequality that needs a product of two facts
Here it multiplies `0 < 1 - c` by the negated goal `x < 0`. -/
example (c x : ℝ) (hc : c < 1) (h : c * x ≤ x) : 0 ≤ x := by
  nlinarith [hc]

/-! ## Using a proved theorem, and the maximum over all actions -/

/-! ### R15. `refine thm fun i => ?_` · goal: the conclusion of `thm` → its last hypothesis at one `i` -/
example {ι : Type} (f g : ι → ℝ) (G : Prop) (thm : (∀ i, f i ≤ g i) → G) (h : ∀ i, f i ≤ g i) : G := by
  refine thm fun i => ?_
  exact h i

/-! ### R16. `rw [e i]` with `e : ∀ i, f i = g i` · goal: `f i` → `g i` -/
example {ι : Type} (f g : ι → ℝ) (e : ∀ i, f i = g i) (i : ι) (P : ℝ → Prop) (h : P (g i)) :
    P (f i) := by
  rw [e i]
  exact h

/-! ### R17. `Finset.le_sup'` · context gains: one value of `f` is at most the maximum of `f` -/
example {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (a : α) (G : Prop)
    (g : f a ≤ Finset.univ.sup' Finset.univ_nonempty f → G) : G := by
  have h := Finset.le_sup' f (Finset.mem_univ a)
  exact g h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A lower bound for a weighted sum: R8, R9, R10 (the weights here have no fixed total) -/
example {ι : Type} [Fintype ι] (w x : ι → ℝ) (b : ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, b ≤ x i) :
    (∑ i, w i) * b ≤ ∑ i, w i * x i := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  exact hx i

/-! ### W2. Looking at the smallest value: R2, R3, R12, R14, R13
Every value of `f` is at least `c` times some value of `f`. Then no value is negative. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hf : ∀ i, ∃ j, c * f j ≤ f i) (i : ι) : 0 ≤ f i := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_min f
  obtain ⟨j, hj⟩ := hf m
  have h := mul_le_mul_of_nonneg_left (hm j) hc
  have h0 : 0 ≤ f m := by nlinarith [hc1]
  linarith [hm i]

end M384Guide
