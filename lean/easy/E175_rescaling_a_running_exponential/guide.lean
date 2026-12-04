/- Guide for E175 (Rescaling a running exponential).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (two rescalings in a row, a sum
with an arbitrary per-term fact).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E175Guide

/-! # Part R · Reference entries -/

/-! ## One term: products of exponentials -/

/-! ### R1. `rw [← Real.exp_add]` · goal: `Real.exp a * Real.exp b` → `Real.exp (a + b)`
`Real.exp_add : Real.exp (x + y) = Real.exp x * Real.exp y`; `←` uses it right to left and merges
two exponentials into one. The exponent is NOT simplified: `rw` writes `a + b` literally. -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (Real.exp (a + b))) : P (Real.exp a * Real.exp b) := by
  rw [← Real.exp_add]
  exact h

/-! ### R2. `rw [sub_add_sub_cancel]` · goal: `a - b + (b - c)` → `a - c`
`sub_add_sub_cancel : a - b + (b - c) = a - c` (in any additive group: `ℤ`, `ℚ`, `ℝ`, `ℂ`).
The middle term `b` must be the same on both sides. If the goal becomes `t = t`, `rw` closes it. -/
example {α : Type} [AddGroup α] (a b c : α) (P : α → Prop) (h : P (a - c)) : P (a - b + (b - c)) := by
  rw [sub_add_sub_cancel]
  exact h

/-! ### R3. `simp [← Real.exp_add]` · goal: R1 and R2 in one step
`simp` merges the exponentials with `Real.exp_add` right to left, then simplifies the exponent with
its own lemmas (`sub_add_sub_cancel` is one of them). -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (Real.exp (a - c))) :
    P (Real.exp (a - b) * Real.exp (b - c)) := by
  simp [← Real.exp_add]
  exact h

/-! ## A sum: factor in, then term by term -/

/-! ### R4. `rw [Finset.sum_mul]` · goal: `(∑ i ∈ s, f i) * b` → `∑ i ∈ s, f i * b`
`Finset.sum_mul : (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a`: a factor on the right of a sum moves
inside it (distributivity, for any finite set `s`). -/
example {ι : Type} (s : Finset ι) (f : ι → ℝ) (b : ℝ) (P : ℝ → Prop) (h : P (∑ i ∈ s, f i * b)) :
    P ((∑ i ∈ s, f i) * b) := by
  rw [Finset.sum_mul]
  exact h

/-! ### R5. `apply Finset.sum_congr rfl` · goal: `∑ i ∈ s, f i = ∑ i ∈ s, g i` → `∀ x ∈ s, f x = g x`
`Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`. `rfl` proves that the two
index sets are the same `s`; what is left is one equation per term. -/
example {ι : Type} (s : Finset ι) (f g : ι → ℝ) (h : ∀ i ∈ s, f i = g i) :
    ∑ i ∈ s, f i = ∑ i ∈ s, g i := by
  apply Finset.sum_congr rfl
  exact h

/-! ### R6. `intro i hi` · context gains `i` and `hi : i ∈ s`; goal: the equation for that `i`
`∀ x ∈ s, Q x` is `∀ x, x ∈ s → Q x`, so `intro` takes two names. -/
example {ι : Type} (s : Finset ι) (Q : ι → Prop) (h : ∀ i, Q i) : ∀ x ∈ s, Q x := by
  intro i hi
  exact h i

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two rescalings in a row (max `b`, then `c`, then `d`) collapse into one: R1, R2 twice -/
example (a b c d : ℝ) :
    Real.exp (a - b) * Real.exp (b - c) * Real.exp (c - d) = Real.exp (a - d) := by
  rw [← Real.exp_add]
  rw [sub_add_sub_cancel]
  rw [← Real.exp_add]
  rw [sub_add_sub_cancel]

/-- The same with R3: `simp` repeats R1 and R2 as often as needed. -/
example (a b c d : ℝ) :
    Real.exp (a - b) * Real.exp (b - c) * Real.exp (c - d) = Real.exp (a - d) := by
  simp [← Real.exp_add]

/-! ### W2. A factor times a sum, when you know the fact for one term: R4, R5, R6 -/
example {ι : Type} (s : Finset ι) (f g : ι → ℝ) (c : ℝ) (h : ∀ i, f i * c = g i) :
    (∑ i ∈ s, f i) * c = ∑ i ∈ s, g i := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  exact h i

end E175Guide
