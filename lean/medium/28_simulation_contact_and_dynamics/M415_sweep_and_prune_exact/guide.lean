/- Guide for M415 (Sweep-and-prune finds exactly the overlapping pairs).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal", and `G` is any goal: the step then changes only the context. A
hypothesis `h` or `g` in an entry is only there to finish the example.
Part W: worked combinations on objects that are NOT the exercise's (numbers with labels, not boxes).
Assumed: Lean basics.
-/
import Mathlib

namespace M415Guide

/-! # Part R · Reference entries -/

/-! ## Induction on a list with hypotheses about it -/

/-! ### R1. `induction l with` · goal → an empty-list goal and a `c :: l` goal
A hypothesis about `l` becomes a premise of the induction hypothesis `ih`. `?_` leaves a case for later; you
can also write its proof there, as W1 does. -/
example {α : Type} (Q P : List α → Prop) (l : List α) (hl : Q l) (h0 : P [])
    (h1 : ∀ c l, (Q l → P l) → Q (c :: l) → P (c :: l)) : P l := by
  induction l with
  | nil => ?_
  | cons c l ih => ?_
  · exact h0
  · exact h1 c l ih hl

/-! ### R2. `simp [D]` · closes a goal about the empty list, or about a concrete list
In the second example the hypothesis says `x ∈ []`, which is `False`: `simp at hx` closes the goal. -/
def Small (z : ℤ) : Prop := z ≤ 9
example : ∀ z ∈ ([3, 5] : List ℤ), Small z := by
  simp [Small]
example (G : Prop) (x : ℕ) (hx : x ∈ ([] : List ℕ)) : G := by
  simp at hx

/-! ### R3. `rw [List.pairwise_cons] at hs` · context: order of `c :: l` → head against tail, and tail -/
example {α : Type} (R : α → α → Prop) (c : α) (l : List α) (G : Prop)
    (g : (∀ q ∈ l, R c q) ∧ l.Pairwise R → G) (hs : (c :: l).Pairwise R) : G := by
  rw [List.pairwise_cons] at hs
  exact g hs

/-! ### R4. `rw [List.forall_mem_cons]` · "for all elements of `c :: l`" → head, and tail -/
example {α : Type} (Q : α → Prop) (c : α) (l : List α) (G : Prop)
    (g : (Q c ∧ ∀ q ∈ l, Q q) → G) (hq : ∀ q ∈ c :: l, Q q) : G := by
  rw [List.forall_mem_cons] at hq
  exact g hq
example {α : Type} (Q : α → Prop) (c : α) (l : List α) (h1 : Q c) (h2 : ∀ q ∈ l, Q q) :
    ∀ q ∈ c :: l, Q q := by
  rw [List.forall_mem_cons]
  exact ⟨h1, h2⟩

/-! ### R5. `have ih := ih h1 h2` · context: supply the premises of `ih`; its conclusion stays -/
example (A B C G : Prop) (g : C → G) (ih : A → B → C) (h1 : A) (h2 : B) : G := by
  have ih := ih h1 h2
  exact g ih

/-! ### R6. `rw [f]` · goal: one step of a recursive function (or the body of a plain definition)
`big m l` lists the labels of the entries whose number is larger than `m`. -/
def big (m : ℤ) : List (ℤ × ℕ) → List ℕ
  | [] => []
  | c :: l => if m < c.1 then c.2 :: big m l else big m l
example (m : ℤ) (c : ℤ × ℕ) (l : List (ℤ × ℕ)) (P : List ℕ → Prop)
    (h : P (if m < c.1 then c.2 :: big m l else big m l)) : P (big m (c :: l)) := by
  rw [big]
  exact h

/-! ## Cases and order -/

/-! ### R7. `split`, then `next h =>` · goal with an `if` → one goal per branch; `h` is the condition
The second example names the condition in both goals at once. -/
example {α : Type} (A : Prop) [Decidable A] (u v : α) (P : α → Prop) (hu : A → P u) (hv : ¬A → P v) :
    P (if A then u else v) := by
  split
  · next h => exact hu h
  · next h => exact hv h
example {α : Type} (A : Prop) [Decidable A] (u v : α) (P : α → Prop) (hu : A → P u) (hv : ¬A → P v) :
    P (if A then u else v) := by
  split <;> rename_i h
  · exact hu h
  · exact hv h

/-! ### R8. `lt_of_lt_of_le`, `le_trans` · context: chain two comparisons -/
example (r s t : ℤ) (G : Prop) (g : r < t → G) (h1 : r < s) (h2 : s ≤ t) : G := by
  have e := lt_of_lt_of_le h1 h2
  exact g e
example (r s t : ℤ) (G : Prop) (g : r ≤ t → G) (h1 : r ≤ s) (h2 : s ≤ t) : G := by
  have e := le_trans h1 h2
  exact g e

/-! ### R9. `rintro ⟨-, b, hb, hq⟩` · goal `(A ∧ ∃ b, …) → G` → context; `-` throws a part away -/
example {α : Type} (A G : Prop) (l : List α) (Q : α → Prop) (g : ∀ b ∈ l, Q b → G) :
    (A ∧ ∃ b, b ∈ l ∧ Q b) → G := by
  rintro ⟨-, b, hb, hq⟩
  exact g b hb hq

/-! ### R10. `exact absurd h (not_le.mpr h')` · closes any goal from `h : s ≤ r` and `h' : r < s` -/
example (r s : ℤ) (G : Prop) (h : s ≤ r) (h' : r < s) : G := by
  exact absurd h (not_le.mpr h')

/-! ## Membership -/

/-! ### R11. `List.mem_cons`, `List.mem_append` · goal: membership in `c :: l`, `l ++ m` → `∨` -/
example {α : Type} (x c : α) (l : List α) (P : Prop → Prop) (h : P (x = c ∨ x ∈ l)) :
    P (x ∈ c :: l) := by
  rw [List.mem_cons]
  exact h
example {α : Type} (x : α) (l m : List α) (P : Prop → Prop) (h : P (x ∈ l ∨ x ∈ m)) :
    P (x ∈ l ++ m) := by
  rw [List.mem_append]
  exact h

/-! ### R12. `grind` · closes a goal that is bookkeeping with `∧ ∨ ∃ ↔`, `=`, `∈ c :: l`, `≤` -/
example (Q : ℤ → Prop) (c : ℤ × ℕ) (l : List (ℤ × ℕ)) (y : ℕ) (hc : Q c.1) :
    (y = c.2 ∨ ∃ z, (z, y) ∈ l ∧ Q z) ↔ ∃ z, (z, y) ∈ c :: l ∧ Q z := by
  grind

/-! ### R13. `hs.imp (fun h => h.2)` · context: weaken the relation of a `Pairwise` -/
example {α : Type} (R T : α → α → Prop) (l : List α) (G : Prop) (g : l.Pairwise T → G)
    (hs : l.Pairwise (fun p q => R p q ∧ T p q)) : G := by
  have e : l.Pairwise T := hs.imp (fun h => h.2)
  exact g e

/-! ### R14. `ext ⟨x, y⟩`, then `rw [List.mem_toFinset]` · equal finite sets of pairs → one pair -/
example (l : List (ℕ × ℕ)) (T : Finset (ℕ × ℕ)) (h : ∀ x y, (x, y) ∈ l ↔ (x, y) ∈ T) :
    l.toFinset = T := by
  ext ⟨x, y⟩
  rw [List.mem_toFinset]
  exact h x y

/-! ### R15. `List.fst_mem_of_mem_zipIdx hq` · context: a labelled element is an element -/
example {α : Type} (l : List α) (q : α × ℕ) (G : Prop) (g : q.1 ∈ l → G) (hq : q ∈ l.zipIdx) : G := by
  have e := List.fst_mem_of_mem_zipIdx hq
  exact g e

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. What a recursive function with an `if` returns: R1, R2, R6, R7, R11, R12
`big` never stops early, so no order is needed here. -/
theorem mem_big (m : ℤ) (y : ℕ) (l : List (ℤ × ℕ)) : y ∈ big m l ↔ ∃ z, (z, y) ∈ l ∧ m < z := by
  induction l with
  | nil => simp [big]
  | cons c l ih =>
    rw [big]
    split
    · next h =>
      rw [List.mem_cons, ih]
      grind
    · next h =>
      rw [ih]
      grind

/-! ### W2. The head of an ordered list is its smallest element: R3, R4 -/
example (c : ℤ) (l : List ℤ) (hs : (c :: l).Pairwise (fun p q => p ≤ q)) : ∀ q ∈ c :: l, c ≤ q := by
  rw [List.pairwise_cons] at hs
  rw [List.forall_mem_cons]
  exact ⟨le_refl c, hs.1⟩

/-! ### W3. A counterexample is data plus computed checks: a list with a number below its label -/
example : ∃ l : List ℕ, (∀ z ∈ l, z ≤ 9) ∧ ∃ p ∈ l.zipIdx, p.1 < p.2 := by
  refine ⟨[4, 0], ?_, (0, 1), ?_, ?_⟩
  · simp
  · decide
  · decide

end M415Guide
