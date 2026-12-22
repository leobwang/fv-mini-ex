/- Guide for E135 (Majority quorums intersect).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (sets of nodes out of 10).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E135Guide

/-- A set of nodes out of 10 is `Big` when it has more than 5 members. -/
def Big (S : Finset (Fin 10)) : Prop := 5 < S.card

/-! # Part R · Reference entries -/

/-! ## Unfolding a definition in a hypothesis -/

/-! ### R1. `unfold D at h` · context: in hypothesis `h`, the defined name `D` → its body
`unfold D at h₁ h₂` does several hypotheses in one step. -/
example (S : Finset (Fin 10)) (G : Prop) (hS : Big S) (h : 5 < S.card → G) : G := by
  unfold Big at hS
  exact h hS

/-! ## Overlap by counting -/

/-! ### R2. `apply Finset.inter_nonempty_of_card_lt_card_add_card hts hus` · goal: `(t ∩ u).Nonempty`
→ `s.card < t.card + u.card`
The lemma: `t ⊆ s → u ⊆ s → s.card < t.card + u.card → (t ∩ u).Nonempty`. Give it the two subset
facts; `apply` turns the last hypothesis into the new goal. -/
example {α : Type} [DecidableEq α] (s t u : Finset α) (hts : t ⊆ s) (hus : u ⊆ s)
    (h : s.card < t.card + u.card) : (t ∩ u).Nonempty := by
  apply Finset.inter_nonempty_of_card_lt_card_add_card hts hus
  exact h

/-! ### R3. `Finset.subset_univ s` · `s ⊆ Finset.univ` · closes the goal
`Finset.univ` is the set of all elements of a finite type such as `Fin n`. -/
example {α : Type} [Fintype α] (s : Finset α) : s ⊆ Finset.univ := by
  exact Finset.subset_univ s

/-! ## The size of the set of all elements -/

/-! ### R4. `rw [Finset.card_univ]` · goal: `Finset.univ.card` → `Fintype.card α` -/
example {α : Type} [Fintype α] (P : ℕ → Prop) (h : P (Fintype.card α)) :
    P (Finset.univ : Finset α).card := by
  rw [Finset.card_univ]
  exact h

/-! ### R5. `rw [Fintype.card_fin]` · goal: `Fintype.card (Fin n)` → `n` -/
example (n : ℕ) (P : ℕ → Prop) (h : P n) : P (Fintype.card (Fin n)) := by
  rw [Fintype.card_fin]
  exact h

/-! ## Arithmetic over ℕ -/

/-! ### R6. `omega` · closes a linear (in)equality over `ℕ` or `ℤ` that follows from the hypotheses
It reads `+`, `-`, `*` by a numeral and `<`, `≤`, `=`; anything else (`S.card`) is an unknown. -/
example (a b c : ℕ) (ha : c < 3 * a) (hb : c < 3 * b) : c < a + 2 * b := by
  omega

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A big set and a set of 5 nodes out of 10 overlap: R1, R2 with R3, R4 → R5, R6 -/
example (A B : Finset (Fin 10)) (hA : Big A) (hB : 5 ≤ B.card) : (A ∩ B).Nonempty := by
  unfold Big at hA
  apply Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ A) (Finset.subset_univ B)
  rw [Finset.card_univ]
  rw [Fintype.card_fin]
  omega

end E135Guide
