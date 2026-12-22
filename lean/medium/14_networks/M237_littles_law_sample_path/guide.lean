/- Guide for M237 (Little's law on a finite sample path).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (an arbitrary relation, numbers below a
bound, items in boxes).
Assumed: Lean basics.
-/
import Mathlib

open Finset

namespace M237Guide

/-! # Part R · Reference entries -/

/-! ## Swapping the order of counting -/

/-- A small definition to unfold. -/
def twice (x : ℕ) : ℕ := x + x

/-! ### R1. `simp only [f]` · goal: the name `f` → its body, also inside a sum -/
example (s : Finset ℕ) (P : ℕ → Prop) (h : P (∑ x ∈ s, (x + x))) : P (∑ x ∈ s, twice x) := by
  simp only [twice]
  exact h

/-! ### R2. `card_filter` · goal: a count → a sum of ones and zeros -/
example {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (P : ℕ → Prop)
    (h : P (∑ i ∈ s, if p i then 1 else 0)) : P (#{i ∈ s | p i}) := by
  simp only [card_filter]
  exact h

/-! ### R3. `rw [sum_comm]` · goal: the outer and the inner sum trade places -/
example {ι κ : Type} (s : Finset ι) (t : Finset κ) (f : ι → κ → ℕ) (P : ℕ → Prop)
    (h : P (∑ y ∈ t, ∑ x ∈ s, f x y)) : P (∑ x ∈ s, ∑ y ∈ t, f x y) := by
  rw [sum_comm]
  exact h

/-! ### R4. `refine sum_congr rfl fun i _ => ?_` · goal: two sums → their terms, for one `i` -/
example {ι : Type} (s : Finset ι) (f g : ι → ℕ) (h : ∀ i, f i = g i) :
    ∑ i ∈ s, f i = ∑ i ∈ s, g i := by
  refine sum_congr rfl fun i _ => ?_
  exact h i

/-! ### R5. `rw [← card_filter]` · goal: a sum of ones and zeros → a count (R2 backwards) -/
example {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (P : ℕ → Prop)
    (h : P (#{i ∈ s | p i})) : P (∑ i ∈ s, if p i then 1 else 0) := by
  rw [← card_filter]
  exact h

/-! ## Recognizing an interval -/

/-! ### R6. `ext t` on finite sets · goal: `A = B` → `t ∈ A ↔ t ∈ B`, context gains `t` -/
example (A B : Finset ℕ) (h : ∀ t, t ∈ A ↔ t ∈ B) : A = B := by
  ext t
  exact h t

/-! ### R7. `mem_filter`, `mem_range`, `mem_Ico` · goal: membership → a condition on `t` -/
example (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (t : ℕ) (P : Prop → Prop)
    (h : P (t ∈ s ∧ p t)) : P (t ∈ {x ∈ s | p x}) := by
  simp only [mem_filter]
  exact h

example (m t : ℕ) (P : Prop → Prop) (h : P (t < m)) : P (t ∈ range m) := by
  simp only [mem_range]
  exact h

example (b c t : ℕ) (P : Prop → Prop) (h : P (b ≤ t ∧ t < c)) : P (t ∈ Ico b c) := by
  simp only [mem_Ico]
  exact h

/-! ### R8. `have hi := h i` · context gains the case `i` of a `∀` fact -/
example {ι : Type} (Q : ι → Prop) (G : Prop) (i : ι) (h : ∀ j, Q j) (g : Q i → G) : G := by
  have hi := h i
  exact g hi

/-! ### R9. `omega` · closes linear facts on ℕ and ℤ, also with `∧` and `↔` -/
example (x b m : ℕ) (hb : b ≤ m) : x < m ∧ x < b ↔ x < b := by
  omega

/-! ### R10. `Nat.card_Ico` · goal: the size of an interval → a subtraction -/
example (b c : ℕ) (P : ℕ → Prop) (h : P (c - b)) : P (#(Ico b c)) := by
  rw [Nat.card_Ico]
  exact h

/-! ## Averages -/

/-! ### R11. `rw [key x h]` · goal: use a theorem `key` that has an assumption, here under a cast -/
example (f g : ℕ → ℕ) (Q : ℕ → Prop) (key : ∀ x, Q x → f x = g x) (x : ℕ) (hx : Q x)
    (P : ℚ → Prop) (h : P (g x : ℚ)) : P (f x : ℚ) := by
  rw [key x hx]
  exact h

/-! ### R12. `field_simp` · closes an equation of fractions, or clears its denominators
It must know that a denominator it cancels is not 0. For a cast `(k : ℚ)`, `hk : 0 < k` is enough. -/
example (x : ℚ) (k : ℕ) (hk : 0 < k) : x / k * k = x := by
  field_simp

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. R2, R3: count the related pairs `(x, y)` by `x`, or by `y` -/
example {ι κ : Type} (s : Finset ι) (t : Finset κ) (r : ι → κ → Prop)
    [∀ x y, Decidable (r x y)] :
    ∑ x ∈ s, #{y ∈ t | r x y} = ∑ y ∈ t, #{x ∈ s | r x y} := by
  simp only [card_filter]
  rw [sum_comm]

/-! ### W2. R6, R7, R9: a filtered `range` is a smaller `range`; then count it -/
theorem range_below (b m : ℕ) (hb : b ≤ m) : {x ∈ range m | x < b} = range b := by
  ext x
  simp only [mem_filter, mem_range]
  omega

example (b m : ℕ) (hb : b ≤ m) : #{x ∈ range m | x < b} = b := by
  have hR := range_below b m hb
  rw [hR]
  rw [card_range]

/-- The average number of items in a box. -/
def perBox (items boxes : ℕ) : ℚ := (items : ℚ) / boxes

/-! ### W3. R1, R12: an average times the number of boxes is the total -/
example (items boxes : ℕ) (hb : 0 < boxes) : perBox items boxes * boxes = items := by
  simp only [perBox]
  field_simp

end M237Guide
