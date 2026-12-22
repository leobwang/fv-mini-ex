/- Guide for E137 (G-counter merge keeps every increment).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (price lists and their minimum).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E137Guide

/-- Two shops' price lists for the items of `ι`; `cheapest p q` is their greatest lower bound. -/
def cheapest {ι : Type} (p q : ι → ℤ) : ι → ℤ := p ⊓ q

/-- The price of buying one of each item. -/
def bill {ι : Type} [Fintype ι] (p : ι → ℤ) : ℤ := ∑ x, p x

/-! # Part R · Reference entries -/

/-! ## One slot of a function -/

/-! ### R1. `unfold D` · goal: the defined name `D` → its body, everywhere in the goal -/
example {ι : Type} (p q : ι → ℤ) (x : ι) (P : ℤ → Prop) (h : P ((p ⊓ q) x)) :
    P (cheapest p q x) := by
  unfold cheapest
  exact h

/-! ### R2. `rw [Pi.sup_apply]` · goal: `(f ⊔ g) i` → `max (f i) (g i)`
`⊔` on functions is computed index by index. On numbers `⊔` is `max`, and Lean prints it that way. -/
example {ι : Type} (f g : ι → ℕ) (i : ι) (P : ℕ → Prop) (h : P (max (f i) (g i))) :
    P ((f ⊔ g) i) := by
  rw [Pi.sup_apply]
  exact h

/-! ## Comparing two sums -/

/-! ### R3. `apply Finset.sum_le_sum` · goal: one sum `≤` another → each term `≤` the matching term
The lemma: `(∀ i ∈ s, f i ≤ g i) → ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i`. A sum written `∑ i, …` is over
`s = Finset.univ`, the set of all indices. -/
example {ι : Type} [Fintype ι] (f g : ι → ℕ) (h : ∀ i ∈ Finset.univ, f i ≤ g i) :
    ∑ i, f i ≤ ∑ i, g i := by
  apply Finset.sum_le_sum
  exact h

/-! ### R4. `intro i hi` · context gains `i` and `hi : i ∈ s`; goal: `∀ i ∈ s, Q i` → `Q i` -/
example {ι : Type} (s : Finset ι) (Q : ι → Prop) (h : ∀ i, Q i) : ∀ i ∈ s, Q i := by
  intro i hi
  exact h i

/-! ## A `max` is at least its arguments -/

/-! ### R5. `exact le_max_left a b` · `a ≤ max a b` · closes the goal -/
example {α : Type} [LinearOrder α] (a b : α) : a ≤ max a b := by
  exact le_max_left a b

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Buying each item where it is cheapest costs at most the first shop's bill
The same route for `⊓` (greatest lower bound, `min` on numbers): R1, R3 → R4, then one slot. -/
example {ι : Type} [Fintype ι] (p q : ι → ℤ) : bill (cheapest p q) ≤ bill p := by
  unfold bill
  apply Finset.sum_le_sum
  intro x hx
  unfold cheapest
  rw [Pi.inf_apply]
  exact min_le_left (p x) (q x)

end E137Guide
