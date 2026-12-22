/- Guide for M238 (M/M/1: the chance that k or more packets are in the system is ρ^k).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. `G` is a
goal that the step leaves alone. A hypothesis `h` in an entry is often only there to finish the example.
Part W: worked combinations on objects that are NOT the exercise's (another number, another event).
Assumed: Lean basics.
-/
import Mathlib

open MeasureTheory ProbabilityTheory

namespace M238Guide

/-! # Part R · Reference entries -/

/-! ## A number of type `unitInterval` is not zero -/

/-! ### R1. `hab.trans hbc` · context gains `a < c`, from `a < b` and `b < c` -/
example (a b c : ℝ) (hab : a < b) (hbc : b < c) (G : Prop) (g : a < c → G) : G := by
  have h := hab.trans hbc
  exact g h

/-! ### R2. `(div_lt_one hb).mpr hab` · context gains `a / b < 1`, from `0 < b` and `a < b` -/
example (a b : ℝ) (hb : 0 < b) (hab : a < b) (G : Prop) (g : a / b < 1 → G) : G := by
  have h1 : a / b < 1 := (div_lt_one hb).mpr hab
  exact g h1

/-! ### R3. `intro h` on a goal `x ≠ y` · context gains `h : x = y`, goal becomes `False` -/
example {α : Type} (x y : α) (hf : x = y → False) : x ≠ y := by
  intro h
  exact hf h

/-! ### R4. `congrArg Subtype.val h` · context gains the equation of the real numbers inside -/
example (x y : unitInterval) (h : x = y) (G : Prop) (g : (x : ℝ) = (y : ℝ) → G) : G := by
  have h0 : (x : ℝ) = (y : ℝ) := congrArg Subtype.val h
  exact g h0

/-! ### R5. `linarith` · closes `False` when the linear hypotheses contradict each other -/
example (a b : ℝ) (h0 : b - a = 0) (h1 : a < b) : False := by
  linarith

/-! ## Rewriting an event -/

/-! ### R6. `ext x` · goal: an equation of sets → "`x` is in the one iff it is in the other" -/
example {α : Type} (A B : Set α) (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  ext x
  exact h x

/-! ### R7. `simp` on set membership · goal: `∈` → the condition it stands for
Shown one lemma at a time; plain `simp` uses them all, and closes the goal. -/
example (s : Finset ℕ) (n : ℕ) : n ∈ {m | m ∉ s} ↔ n ∈ (↑s : Set ℕ)ᶜ := by
  simp only [Set.mem_setOf_eq]
  simp only [Set.mem_compl_iff]
  simp only [Finset.mem_coe]

/-! ## Probabilities -/

/-! ### R8. `probReal_compl_eq_one_sub` · goal: probability of a complement → `1 - …`
`Finset.measurableSet _` proves that a finite set is measurable. -/
example (μ : Measure ℕ) [IsProbabilityMeasure μ] (s : Finset ℕ) (P : ℝ → Prop)
    (h : P (1 - μ.real ↑s)) : P (μ.real (↑s)ᶜ) := by
  rw [probReal_compl_eq_one_sub (Finset.measurableSet _)]
  exact h

/-! ### R9. `← sum_measureReal_singleton` · goal: probability of a finite set → a sum over its elements -/
example (μ : Measure ℕ) [IsProbabilityMeasure μ] (s : Finset ℕ) (P : ℝ → Prop)
    (h : P (∑ b ∈ s, μ.real {b})) : P (μ.real ↑s) := by
  rw [← sum_measureReal_singleton]
  exact h

/-! ### R10. `simp only [geometricMeasure_real_singleton hq]` · goal: probability of one number → formula
`simp only` also works below a `∑`, where `rw` cannot go. -/
example (q : unitInterval) (hq : q ≠ 0) (s : Finset ℕ) (P : ℝ → Prop)
    (h : P (∑ n ∈ s, (1 - (q : ℝ)) ^ n * q)) : P (∑ n ∈ s, (geometricMeasure q).real {n}) := by
  simp only [geometricMeasure_real_singleton hq]
  exact h

/-! ## Finite sums and the geometric series -/

/-! ### R11. `← Finset.sum_mul` · goal: a common right factor moves out of the sum -/
example (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) (P : ℝ → Prop) (h : P ((∑ i ∈ s, f i) * c)) :
    P (∑ i ∈ s, f i * c) := by
  rw [← Finset.sum_mul]
  exact h

/-! ### R12. `have hc : (c : ℝ) = … := rfl` · context gains the number inside a defined `unitInterval` -/
noncomputable def c : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
example (G : Prop) (g : (c : ℝ) = 1 / 3 → G) : G := by
  have hc : (c : ℝ) = 1 / 3 := rfl
  exact g hc

/-! ### R13. `sub_sub_cancel` · `a - (a - b) = b` · goal -/
example (a b : ℝ) (P : ℝ → Prop) (h : P b) : P (a - (a - b)) := by
  rw [sub_sub_cancel]
  exact h

/-! ### R14. `geom_sum_mul_neg` · goal: finite geometric series times `1 - x` → `1 - x ^ n` -/
example (x : ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (1 - x ^ n)) :
    P ((∑ i ∈ Finset.range n, x ^ i) * (1 - x)) := by
  rw [geom_sum_mul_neg]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A defined `unitInterval` is not zero: R3, R4, R5 -/
example : c ≠ 0 := by
  intro h
  have h0 : (1 / 3 : ℝ) = 0 := congrArg Subtype.val h
  linarith

/-! ### W2. The probability of "any number except 5": R6, R7, then R8, R10 -/
example (q : unitInterval) (hq : q ≠ 0) :
    (geometricMeasure q).real {n | n ≠ 5} = 1 - (1 - (q : ℝ)) ^ 5 * q := by
  have hset : {n | n ≠ 5} = ({5} : Set ℕ)ᶜ := by
    ext n
    simp
  rw [hset]
  rw [probReal_compl_eq_one_sub (measurableSet_singleton 5)]
  rw [geometricMeasure_real_singleton hq]

/-! ### W3. From a probability of a finite set to a formula: R9, R10, R11 -/
example (q : unitInterval) (hq : q ≠ 0) (s : Finset ℕ) :
    (geometricMeasure q).real ↑s = (∑ n ∈ s, (1 - (q : ℝ)) ^ n) * q := by
  rw [← sum_measureReal_singleton]
  simp only [geometricMeasure_real_singleton hq]
  rw [← Finset.sum_mul]

end M238Guide
