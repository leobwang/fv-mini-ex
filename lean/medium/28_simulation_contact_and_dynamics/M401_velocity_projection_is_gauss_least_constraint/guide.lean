/- Guide for M401 (Velocity projection is Gauss's principle of least constraint).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`, and `Q` is
a goal that the step leaves alone. A hypothesis `h` in an entry is only there to finish the example; it
shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (sums of squares).
Assumed: Lean basics.
-/
import Mathlib

namespace M401Guide

/-! # Part R · Reference entries -/

/-! ## A sum with one positive term is positive -/

/-! ### R1. `obtain ⟨i, hi⟩ := Function.ne_iff.mp h` · context: `f ≠ g` → an index where they differ
`Function.ne_iff : f ≠ g ↔ ∃ a, f a ≠ g a`, and `.mp` is its left-to-right direction. -/
example {n : ℕ} (f : Fin n → ℝ) (Q : Prop) (hQ : ∀ i, f i ≠ 0 → Q) (h : f ≠ 0) : Q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact hQ i hi

/-! ### R2. `rw [Pi.zero_apply] at hi` · context: the zero function at `i`, `0 i` → the number `0` -/
example {n : ℕ} (f : Fin n → ℝ) (i : Fin n) (Q : Prop) (hQ : f i ≠ 0 → Q)
    (hi : f i ≠ (0 : Fin n → ℝ) i) : Q := by
  rw [Pi.zero_apply] at hi
  exact hQ hi

/-! ### R3. `apply Finset.sum_pos'` · goal `0 < ∑ i, f i` → two goals: all terms ≥ 0; one term > 0
`Finset.univ` is the set of all indices, and `Finset.mem_univ i : i ∈ Finset.univ`. -/
example {n : ℕ} (f : Fin n → ℝ) (j : Fin n) (h0 : ∀ i, 0 ≤ f i) (hj : 0 < f j) : 0 < ∑ i, f i := by
  apply Finset.sum_pos'
  intro i _
  exact h0 i
  refine ⟨j, Finset.mem_univ j, ?_⟩
  exact hj

/-! ### R4. `have h := hc i`, then `positivity` · closes `0 ≤ X` or `0 < X`
`positivity` reads signs from the context, but it does not apply a `∀` statement: add its instance first.
For a strict `0 < x ^ 2 / c i` it also needs `x ≠ 0`. -/
example {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (i : Fin n) (x : ℝ) : 0 ≤ x ^ 2 / c i := by
  have h := hc i
  positivity

example {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (i : Fin n) (x : ℝ) (hx : x ≠ 0) :
    0 < x ^ 2 / c i := by
  have h := hc i
  positivity

/-! ## Algebra of sums -/

/-! ### R5. `rw [Finset.mul_sum]` · goal: a factor in front of a sum → inside the sum -/
example {n : ℕ} (c : ℝ) (f : Fin n → ℝ) (P : ℝ → Prop) (h : P (∑ i, c * f i)) :
    P (c * ∑ i, f i) := by
  rw [Finset.mul_sum]
  exact h

/-! ### R6. `rw [← Finset.sum_sub_distrib]`, `rw [← Finset.sum_add_distrib]` · goal: two sums → one -/
example {n : ℕ} (f g : Fin n → ℝ) (P : ℝ → Prop) (h : P (∑ i, (f i - g i))) :
    P (∑ i, f i - ∑ i, g i) := by
  rw [← Finset.sum_sub_distrib]
  exact h

example {n : ℕ} (f g : Fin n → ℝ) (P : ℝ → Prop) (h : P (∑ i, (f i + g i))) :
    P (∑ i, f i + ∑ i, g i) := by
  rw [← Finset.sum_add_distrib]
  exact h

/-! ### R7. `apply Finset.sum_congr rfl`, then `intro i _` · goal: equal sums → equal terms -/
example {n : ℕ} (f g : Fin n → ℝ) (h : ∀ i, f i = g i) : ∑ i, f i = ∑ i, g i := by
  apply Finset.sum_congr rfl
  intro i _
  exact h i

/-! ### R8. `simp only [d]` · goal: the name `d` → its body, with the arguments put in -/
noncomputable def shift {n : ℕ} (a : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i + a
example {n : ℕ} (a : ℝ) (x : Fin n → ℝ) (i : Fin n) (P : ℝ → Prop) (h : P (x i + a)) :
    P (shift a x i) := by
  simp only [shift]
  exact h

/-! ### R11. `simp only [Pi.sub_apply]` · goal: a coordinate of `f - g` → a difference of numbers -/
example {n : ℕ} (f g : Fin n → ℝ) (i : Fin n) (P : ℝ → Prop) (h : P (f i - g i)) :
    P ((f - g) i) := by
  simp only [Pi.sub_apply]
  exact h

/-! For `0 - f` two more lemmas clean up: `zero_sub : 0 - a = -a` and `neg_sq : (-a) ^ 2 = a ^ 2`. -/
example {n : ℕ} (f : Fin n → ℝ) (i : Fin n) (P : ℝ → Prop) (h : P (f i ^ 2)) :
    P ((0 - f) i ^ 2) := by
  simp only [Pi.sub_apply, Pi.zero_apply]
  simp only [zero_sub]
  simp only [neg_sq]
  exact h

/-! ## Fractions -/

/-! ### R9. `rw [div_mul_cancel₀ _ hb]` · goal: `a / b * b` → `a`, given `hb : b ≠ 0`
From `hD : 0 < b`, `hD.ne'` is a proof of `b ≠ 0`. -/
example (a b : ℝ) (hD : 0 < b) (P : ℝ → Prop) (h : P a) : P (a / b * b) := by
  rw [div_mul_cancel₀ _ hD.ne']
  exact h

/-! ### R10. `field_simp` · goal: an equation with `/` → an equation without `/`
It must know that the denominator is not 0. `h : 0 < c i` in the context is enough; `∀ i, 0 < c i` is not. -/
example {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (i : Fin n) (x y : ℝ) (hxy : x = c i * y) :
    x / c i = y := by
  have h := hc i
  field_simp
  exact hxy

/-! ## Inequalities -/

/-! ### R12. `apply Finset.sum_nonneg` · goal `0 ≤ ∑ i, f i` → every term is ≥ 0 -/
example {n : ℕ} (f : Fin n → ℝ) (h : ∀ i, 0 ≤ f i) : 0 ≤ ∑ i, f i := by
  apply Finset.sum_nonneg
  intro i _
  exact h i

/-! ### R13. `linarith` · closes a goal that is a linear combination of hypotheses -/
example (A B C : ℝ) (h : A = B + C) (h0 : 0 ≤ C) : B ≤ A := by
  linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. From `f ≠ 0` to a positive sum: R1, R2, R3, R4 -/
example {n : ℕ} (f : Fin n → ℝ) (hf : f ≠ 0) : 0 < ∑ i, f i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
  rw [Pi.zero_apply] at hi
  apply Finset.sum_pos'
  · intro k _
    positivity
  · refine ⟨i, Finset.mem_univ i, ?_⟩
    positivity

/-! ### W2. An identity between sums: make one sum of each side (R5, R6), then compare terms (R7) -/
example {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) :
    ∑ i, shift a x i * y i = ∑ i, x i * y i + a * ∑ i, y i := by
  rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [shift]
  ring

/-! ### W3. Functions subtracted as wholes: go to coordinates first (R11), then R7 -/
example {n : ℕ} (x y : Fin n → ℝ) : ∑ i, (x - y) i ^ 2 = ∑ i, (y - x) i ^ 2 := by
  simp only [Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

end M401Guide
