/- Guide for E144 (Selection over UNION ALL keeps multiplicities).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on statements that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

namespace E144Guide

/-! # Part R · Reference entries -/

/-! ## Reading off multiplicities -/

/-! ### R1. `Multiset.count_filter` · goal: copies of `a` that pass the filter → an `if` on `q a` -/
example {α : Type} [DecidableEq α] (q : α → Prop) [DecidablePred q] (S : Multiset α) (a : α)
    (P : ℕ → Prop) (h : P (if q a then Multiset.count a S else 0)) :
    P (Multiset.count a (Multiset.filter q S)) := by
  rw [Multiset.count_filter]
  exact h

/-! ### R2. `Multiset.count_add` · goal: copies in `S + T` (UNION ALL) → copies in `S` plus copies in `T` -/
example {α : Type} [DecidableEq α] (S T : Multiset α) (a : α)
    (P : ℕ → Prop) (h : P (Multiset.count a S + Multiset.count a T)) :
    P (Multiset.count a (S + T)) := by
  rw [Multiset.count_add]
  exact h

/-! ## The other route: filter each table first -/

/-! ### R3. `Multiset.filter_add` · goal: the filter of `S + T` → the sum of the two filters -/
example {α : Type} (q : α → Prop) [DecidablePred q] (S T : Multiset α)
    (P : Multiset α → Prop) (h : P (Multiset.filter q S + Multiset.filter q T)) :
    P (Multiset.filter q (S + T)) := by
  rw [Multiset.filter_add]
  exact h

/-! ### R4. `split_ifs with hc` · goal → two goals, one per branch; context gains `hc : c` or `hc : ¬c`
Every `if c` in the goal with the same condition `c` is decided at once. -/
example (c : Prop) [Decidable c] (x y : ℕ) (P : ℕ → ℕ → Prop) (h1 : P x y) (h2 : P 0 0) :
    P (if c then x else 0) (if c then y else 0) := by
  split_ifs with hc
  · exact h1
  · exact h2

/-! ## EXCEPT ALL -/

/-! ### R5. `Multiset.count_sub` · goal: copies in `S - T` (EXCEPT ALL) → truncated difference of copies
`-` on `ℕ` stops at 0, so a row never has a negative number of copies. -/
example {α : Type} [DecidableEq α] (S T : Multiset α) (a : α)
    (P : ℕ → Prop) (h : P (Multiset.count a S - Multiset.count a T)) :
    P (Multiset.count a (S - T)) := by
  rw [Multiset.count_sub]
  exact h

/-! # Part W · Worked combinations (not the exercise's statement) -/

/-! ### W1. A condition and its negation split a table without losing copies (R2, R1 twice, R4) -/
example (S : Multiset ℕ) (a : ℕ) :
    Multiset.count a (S.filter (fun x => x < 5) + S.filter (fun x => ¬x < 5)) =
      Multiset.count a S := by
  rw [Multiset.count_add]
  rw [Multiset.count_filter, Multiset.count_filter]
  split_ifs with hc
  · rw [Nat.add_zero]
  · rw [Nat.zero_add]

/-! ### W2. EXCEPT ALL undoes UNION ALL, copy by copy (R5, R2) -/
example (S T : Multiset ℕ) (a : ℕ) : Multiset.count a (S + T - T) = Multiset.count a S := by
  rw [Multiset.count_sub]
  rw [Multiset.count_add]
  rw [Nat.add_sub_cancel]

/-! ### W3. Concrete bags: every copy counts, and order does not matter -/
example : Multiset.count 7 (({7, 3, 7} : Multiset ℕ) + {7}) = 3 := by decide
example : ({7, 3, 7} : Multiset ℕ) = {3, 7, 7} := by decide
example : ({7, 3, 7} : Multiset ℕ) ≠ {3, 7} := by decide

end E144Guide
