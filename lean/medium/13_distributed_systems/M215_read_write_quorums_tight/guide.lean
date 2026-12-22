/- Guide for M215 (Read/write quorums: R + W > N, and it is tight).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (sets of nodes out of 10).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace M215Guide

/-- A set of nodes out of 10 is `Big` when it has more than 5 members. -/
def Big (S : Finset (Fin 10)) : Prop := 5 < S.card

/-! # Part R · Reference entries -/

/-! ## Two sets that must overlap -/

/-! ### R1. `unfold D at h` · context: in hypothesis `h`, the defined name `D` → its body -/
example (S : Finset (Fin 10)) (G : Prop) (hS : Big S) (h : 5 < S.card → G) : G := by
  unfold Big at hS
  exact h hS

/-! ### R2. `apply Finset.inter_nonempty_of_card_lt_card_add_card hts hus` · goal: `(t ∩ u).Nonempty`
→ `s.card < t.card + u.card`
The lemma: `t ⊆ s → u ⊆ s → s.card < t.card + u.card → (t ∩ u).Nonempty`. Give it the two subset
facts; `apply` turns the last hypothesis into the new goal. -/
example {α : Type} [DecidableEq α] (s t u : Finset α) (hts : t ⊆ s) (hus : u ⊆ s)
    (h : s.card < t.card + u.card) : (t ∩ u).Nonempty := by
  apply Finset.inter_nonempty_of_card_lt_card_add_card hts hus
  exact h

/-! ### R3. `Finset.subset_univ s` · proves `s ⊆ Finset.univ` · closes the goal
`Finset.univ` is the set of all elements of a finite type such as `Fin n`. -/
example {α : Type} [Fintype α] (s : Finset α) : s ⊆ Finset.univ := by
  exact Finset.subset_univ s

/-! ### R4. `rw [Finset.card_univ]` · goal: `Finset.univ.card` → `Fintype.card α` -/
example {α : Type} [Fintype α] (P : ℕ → Prop) (h : P (Fintype.card α)) :
    P (Finset.univ : Finset α).card := by
  rw [Finset.card_univ]
  exact h

/-! ### R5. `rw [Fintype.card_fin]` · goal: `Fintype.card (Fin n)` → `n` -/
example (n : ℕ) (P : ℕ → Prop) (h : P n) : P (Fintype.card (Fin n)) := by
  rw [Fintype.card_fin]
  exact h

/-! ### R6. `omega` · closes a linear (in)equality over `ℕ` or `ℤ` that follows from the hypotheses
It reads `+`, `-`, `*` by a numeral and `<`, `≤`, `=`; anything else (`S.card`) is an unknown.
Subtraction on `ℕ` stops at 0, and `omega` knows that. -/
example (a b c : ℕ) (h : 2 * a + b ≤ c) : b ≤ c - a := by
  omega

/-! ## Building two sets that do not overlap -/

/-! ### R7. `rw [Fin.card_filter_val_lt]` · goal: number of `i : Fin n` with `i.val < m` → `min n m`
`Finset.univ.filter p` is the set of all elements that satisfy `p`. The infoview prints it as
`{i | ↑i < m}`, where `↑i` is `i.val`, the index as a natural number. -/
example (n m : ℕ) (P : ℕ → Prop) (h : P (min n m)) :
    P (Finset.univ.filter (fun i : Fin n => i.val < m)).card := by
  rw [Fin.card_filter_val_lt]
  exact h

/-! ### R8. `omega` with `min` · closes a goal that mentions `min a b` or `max a b` over `ℕ` or `ℤ` -/
example (a b : ℕ) (h : a + 2 ≤ b) : min a b = a := by
  omega

/-! ### R9. `refine ⟨a, b, ?_, ?_, ?_⟩` · goal: `∃ x y, …` → the three parts of the `∧`, for `x := a`, `y := b` -/
example {α : Type} (a b : α) (P Q : α → Prop) (T : α → α → Prop) (hP : P a) (hQ : Q b) (hT : T a b) :
    ∃ x y, P x ∧ Q y ∧ T x y := by
  refine ⟨a, b, ?_, ?_, ?_⟩
  exacts [hP, hQ, hT]

/-! ### R10. `unfold D` · goal: the defined name `D` → its body (R1, in the goal) -/
example (S : Finset (Fin 10)) (h : 5 < S.card) : Big S := by
  unfold Big
  exact h

/-! ### R11. `rw [h]` that also closes the goal · after rewriting, `rw` tries `rfl`, which proves `a ≤ a` -/
example (a b : ℕ) (h : b = a) : a ≤ b := by
  rw [h]

/-! ### R12. `rw [Finset.card_compl]` · goal: `sᶜ.card` → `Fintype.card α - s.card`
`sᶜ` is the complement: every element that is not in `s`. -/
example {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (P : ℕ → Prop)
    (h : P (Fintype.card α - s.card)) : P sᶜ.card := by
  rw [Finset.card_compl]
  exact h

/-! ### R13. `disjoint_compl_right` · proves `Disjoint s sᶜ` · closes the goal
`Disjoint s t` says that `s` and `t` have no common element. -/
example {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) : Disjoint s sᶜ := by
  exact disjoint_compl_right

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two sets inside a set `S` of at most 8 nodes overlap: R1, R2, R6
Here the subset facts are hypotheses, and `hS` bounds the size of `S`. -/
example (S A B : Finset (Fin 10)) (hS : S.card ≤ 8) (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hA : Big A) (hB : 3 ≤ B.card) : (A ∩ B).Nonempty := by
  unfold Big at hA
  apply Finset.inter_nonempty_of_card_lt_card_add_card hAS hBS
  omega

/-! ### W2. Counting a complement: 6 of the 10 nodes have index at least 4: R12, R5, R7, R8 -/
example : (Finset.univ.filter (fun i : Fin 10 => i.val < 4))ᶜ.card = 6 := by
  rw [Finset.card_compl]
  rw [Fintype.card_fin]
  rw [Fin.card_filter_val_lt]
  omega

/-! ### W3. Splitting the 10 nodes into two parts, with a set and its complement as witnesses: R9, R13
The first goal is closed by the library lemma `Finset.union_compl s : s ∪ sᶜ = Finset.univ`. The
exercise does not need it. -/
example : ∃ A B : Finset (Fin 10), A ∪ B = Finset.univ ∧ Disjoint A B := by
  refine ⟨{0, 1, 2}, {0, 1, 2}ᶜ, ?_, ?_⟩
  · exact Finset.union_compl _
  · exact disjoint_compl_right

end M215Guide
