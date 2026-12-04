/- Guide for H186 (LRU keeps every page of a phase).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The simulator entries use E168's unbounded cache `coldMisses`, NOT LRU; `twice` stands for any
definition you unfold.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics, E168 (`decide` on a simulator) and M316 (new pages cost misses).
-/
import Mathlib

namespace H186Guide

/-- Misses of an unbounded cache: `seen` is what it holds, `σ` the requests still to serve. -/
def coldMisses : List ℕ → List ℕ → ℕ
  | _, [] => 0
  | seen, x :: σ => (if x ∈ seen then 0 else 1) + coldMisses (x :: seen) σ

/-- A definition to unfold: a list followed by itself. -/
def twice (l : List ℕ) : List ℕ := l ++ l

/-! # Part R · Reference entries -/

/-! ## A prefix that fits survives `take` -/

/-! ### R1. `List.take_append` · goal: `take i (l₁ ++ l₂)` → `take i l₁ ++ take (i - l₁.length) l₂` -/
example {α : Type} (i : ℕ) (l₁ l₂ : List α) (P : List α → Prop)
    (h : P (List.take i l₁ ++ List.take (i - l₁.length) l₂)) : P (List.take i (l₁ ++ l₂)) := by
  rw [List.take_append]
  exact h

/-! ### R2. `List.take_of_length_le` · `l.length ≤ i → take i l = l` · goal rewritten, plus the
side goal `l.length ≤ i`; write `rw [List.take_of_length_le h]` when you have `h` -/
example {α : Type} (i : ℕ) (l : List α) (P : List α → Prop) (h : P l) (hl : l.length ≤ i) :
    P (List.take i l) := by
  rw [List.take_of_length_le]
  exact h
  exact hl

/-! ## Erasing from an append -/

/-! ### R3. `rw [twice]` · goal: a defined name applied to arguments → its body -/
example (l : List ℕ) (P : List ℕ → Prop) (h : P (l ++ l)) : P (twice l) := by
  rw [twice]
  exact h

/-! ### R4. `List.erase_append_left` · `a ∈ l₁ → (l₁ ++ l₂).erase a = l₁.erase a ++ l₂` -/
example {α : Type} [DecidableEq α] (a : α) (l₁ l₂ : List α) (ha : a ∈ l₁) (P : List α → Prop)
    (h : P (l₁.erase a ++ l₂)) : P ((l₁ ++ l₂).erase a) := by
  rw [List.erase_append_left _ ha]
  exact h

/-! ### R5. `List.cons_append` · `(a :: l₁) ++ l₂ = a :: (l₁ ++ l₂)`; right to left it regroups
`a :: (l₁ ++ l₂)` as an append with the prefix `a :: l₁` -/
example {α : Type} (a : α) (l₁ l₂ : List α) (P : List α → Prop) (h : P (a :: l₁ ++ l₂)) :
    P (a :: (l₁ ++ l₂)) := by
  rw [← List.cons_append]
  exact h

/-! ## Permutations: moving `a` to the front -/

/-! ### R6. `List.perm_cons_erase` · `a ∈ l → l.Perm (a :: l.erase a)` · context gains `hp` -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (ha : a ∈ l) (G : Prop)
    (g : l.Perm (a :: l.erase a) → G) : G := by
  have hp := List.perm_cons_erase ha
  exact g hp

/-! ### R7. `List.Perm.length_eq` · `l₁.Perm l₂ → l₁.length = l₂.length` -/
example {α : Type} (l₁ l₂ : List α) (hp : l₁.Perm l₂) (P : ℕ → Prop) (h : P l₁.length) :
    P l₂.length := by
  rw [← hp.length_eq]
  exact h

/-! ### R8. `List.erase_append_right` · `a ∉ l₁ → (l₁ ++ l₂).erase a = l₁ ++ l₂.erase a` -/
example {α : Type} [DecidableEq α] (a : α) (l₁ l₂ : List α) (ha : a ∉ l₁) (P : List α → Prop)
    (h : P (l₁ ++ l₂.erase a)) : P ((l₁ ++ l₂).erase a) := by
  rw [List.erase_append_right _ ha]
  exact h

/-! ## Induction for every prefix -/

/-! ### R9. `induction φ with | nil => ?_ | cons x φ ih => ?_` · goal list: one goal for `[]`,
one for `x :: φ` with `ih`; a statement that starts with `∀ A` keeps it in `ih` -/
example {α : Type} (Q : List α → List α → Prop) (h0 : ∀ A, Q A [])
    (hs : ∀ x φ, (∀ A, Q A φ) → ∀ A, Q A (x :: φ)) (φ : List α) : ∀ A, Q A φ := by
  induction φ with | nil => ?_ | cons x φ ih => ?_
  · exact h0
  · exact hs x φ ih

/-! ### R10. `intro A hA` · context gains `A` and `hA`; goal: what follows the `∀` and `→` -/
example {α : Type} (Q S : List α → Prop) (h : ∀ A, Q A → S A) : ∀ A, Q A → S A := by
  intro A hA
  exact h A hA

/-! ## Counting pages: `List.toFinset` and `Finset.card` -/

/-! ### R11. `List.toFinset_card_of_nodup` · `l.Nodup → l.toFinset.card = l.length`;
right to left it turns a length into a card -/
example {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (P : ℕ → Prop)
    (h : P l.toFinset.card) : P l.length := by
  rw [← List.toFinset_card_of_nodup hl]
  exact h

/-! ### R12. `refine le_trans ?_ h` · goal `a ≤ c`, with `h : b ≤ c` → goal `a ≤ b` -/
example (a b c : ℕ) (hab : a ≤ b) (h : b ≤ c) : a ≤ c := by
  refine le_trans ?_ h
  exact hab

/-! ### R13. `apply Finset.card_le_card` · goal `s.card ≤ t.card` → goal `s ⊆ t` -/
example {α : Type} (s t : Finset α) (h : s ⊆ t) : s.card ≤ t.card := by
  apply Finset.card_le_card
  exact h

/-! ### R14. `Finset.subset_union_left` · closes `s ⊆ s ∪ t` -/
example {α : Type} [DecidableEq α] (s t : Finset α) : s ⊆ s ∪ t := by
  exact Finset.subset_union_left

/-! ### R15. `List.toFinset_cons` · goal: `(a :: l).toFinset` → `insert a l.toFinset` -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (P : Finset α → Prop)
    (h : P (insert a l.toFinset)) : P (a :: l).toFinset := by
  rw [List.toFinset_cons]
  exact h

/-! ### R16. `Finset.union_insert` · `s ∪ insert a t = insert a (s ∪ t)`;
`rw [...] at hk ⊢` rewrites the hypothesis `hk` and the goal at once -/
example {α : Type} [DecidableEq α] (a : α) (s t : Finset α) (k : ℕ)
    (hk : (s ∪ insert a t).card ≤ k) (P : Finset α → Prop)
    (g : (insert a (s ∪ t)).card ≤ k → P (insert a (s ∪ t))) : P (s ∪ insert a t) := by
  rw [Finset.union_insert] at hk ⊢
  exact g hk

/-! ## Hit or miss -/

/-! ### R17. `by_cases hx : a ∈ l` · goal list: the same goal twice, with `hx : a ∈ l`, then
with `hx : a ∉ l` -/
example {α : Type} (a : α) (l : List α) (G : Prop) (g1 : a ∈ l → G) (g2 : a ∉ l → G) : G := by
  by_cases hx : a ∈ l
  · exact g1 hx
  · exact g2 hx

/-! ### R18. `obtain ⟨R', hR'⟩ := h` · context: `h : ∃ R', Q R'` → a witness `R'` and `hR' : Q R'` -/
example {α : Type} (Q : List α → Prop) (G : Prop) (h : ∃ R', Q R') (g : ∀ R', Q R' → G) : G := by
  obtain ⟨R', hR'⟩ := h
  exact g R' hR'

/-! ### R19. `List.toFinset_eq_of_perm` · `l₁.Perm l₂ → l₁.toFinset = l₂.toFinset` -/
example {α : Type} [DecidableEq α] (l₁ l₂ : List α) (hp : l₁.Perm l₂) (P : Finset α → Prop)
    (h : P l₁.toFinset) : P l₂.toFinset := by
  rw [← List.toFinset_eq_of_perm _ _ hp]
  exact h

/-! ### R20. `Finset.insert_eq_of_mem` · `a ∈ s → insert a s = s`; prove the premise inline with
`(by simp [ha])` when `ha : a ∈ l` and `s` is built from `l.toFinset` -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (t : Finset α) (ha : a ∈ l)
    (P : Finset α → Prop) (h : P (l.toFinset ∪ t)) : P (insert a (l.toFinset ∪ t)) := by
  rw [Finset.insert_eq_of_mem (by simp [ha])]
  exact h

/-! ### R21. `List.Perm.nodup` · `l₁.Perm l₂ → l₁.Nodup → l₂.Nodup`: write `hp.nodup hl` -/
example {α : Type} (l₁ l₂ : List α) (hp : l₁.Perm l₂) (hl : l₁.Nodup) : l₂.Nodup := by
  exact hp.nodup hl

/-! ### R22. `rw [coldMisses]` · goal: a recursive simulator on `x :: σ` → one request served
`rw` picks the equation whose pattern matches (`x :: σ`, not `[]`). -/
example (seen : List ℕ) (x : ℕ) (σ : List ℕ) (P : ℕ → Prop)
    (h : P ((if x ∈ seen then 0 else 1) + coldMisses (x :: seen) σ)) :
    P (coldMisses seen (x :: σ)) := by
  rw [coldMisses]
  exact h

/-! ### R23. `if_pos`, `if_neg` · `c → (if c then a else b) = a`, `¬c → (if c then a else b) = b` -/
example (c : Prop) [Decidable c] (hc : c) (a b : ℕ) (P : ℕ → Prop) (h : P a) :
    P (if c then a else b) := by
  rw [if_pos hc]
  exact h

/-! ### R24. `Finset.insert_union` · `insert a s ∪ t = insert a (s ∪ t)` -/
example {α : Type} [DecidableEq α] (a : α) (s t : Finset α) (P : Finset α → Prop)
    (h : P (insert a (s ∪ t))) : P (insert a s ∪ t) := by
  rw [Finset.insert_union]
  exact h

/-! ### R25. `List.Nodup.cons` · `a ∉ l → l.Nodup → (a :: l).Nodup`: write `hl.cons ha` -/
example {α : Type} (a : α) (l : List α) (ha : a ∉ l) (hl : l.Nodup) : (a :: l).Nodup := by
  exact hl.cons ha

/-! ### R26. `split_ifs` · goal list: an `if c` in the goal → one goal with `c`, one with `¬c` -/
example (c : Prop) [Decidable c] (n m : ℕ) (h : n + 1 ≤ m) : (if c then 0 else 1) + n ≤ m := by
  split_ifs
  · omega
  · omega

/-! ### R27. `omega` · closes linear arithmetic over `ℕ`, using the hypotheses; a term it does not
understand (`coldMisses …`, `s.card`) counts as one unknown -/
example (s : Finset ℕ) (m n : ℕ) (h1 : m + n ≤ s.card) (h2 : s.card ≤ n + 1) : m ≤ 1 := by
  omega

/-! ## Where the pages of a step come from -/

/-! ### R28. `List.mem_toFinset` · `a ∈ l.toFinset ↔ a ∈ l` -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (G : Prop) (g : a ∈ l → G)
    (hy : a ∈ l.toFinset) : G := by
  rw [List.mem_toFinset] at hy
  exact g hy

/-! ### R29. `List.mem_of_mem_take` · `a ∈ take i l → a ∈ l` -/
example {α : Type} (a : α) (i : ℕ) (l : List α) (hy : a ∈ List.take i l) : a ∈ l := by
  exact List.mem_of_mem_take hy

/-! ### R30. `rcases List.mem_cons.1 h with h | h` · context: `h : a ∈ b :: l` → two goals, one with
`h : a = b`, one with `h : a ∈ l` -/
example {α : Type} (a b : α) (l : List α) (G : Prop) (g1 : a = b → G) (g2 : a ∈ l → G)
    (h : a ∈ b :: l) : G := by
  rcases List.mem_cons.1 h with h | h
  · exact g1 h
  · exact g2 h

/-! ### R31. `List.mem_of_mem_erase` · `a ∈ l.erase b → a ∈ l` -/
example {α : Type} [DecidableEq α] (a b : α) (l : List α) (h : a ∈ l.erase b) : a ∈ l := by
  exact List.mem_of_mem_erase h

/-! ## New pages against the cache (M316) -/

/-! ### R32. `Finset.insert_sdiff_of_mem` · `a ∈ t → insert a s \ t = s \ t` -/
example {α : Type} [DecidableEq α] (a : α) (s t : Finset α) (ha : a ∈ t) (P : Finset α → Prop)
    (h : P (s \ t)) : P (insert a s \ t) := by
  rw [Finset.insert_sdiff_of_mem _ ha]
  exact h

/-! ### R33. `Finset.sdiff_subset_sdiff` · `s ⊆ t → v ⊆ u → s \ u ⊆ t \ v`: removing a SMALLER
set leaves more -/
example {α : Type} [DecidableEq α] (s u v : Finset α) (hvu : v ⊆ u) : s \ u ⊆ s \ v := by
  exact Finset.sdiff_subset_sdiff (Finset.Subset.refl s) hvu

/-! ### R34. `intro y hy`, `simp only [Finset.mem_sdiff, Finset.mem_insert] at hy ⊢`, `tauto` ·
a `Finset` inclusion → statements about one element `y` → closed by propositional logic -/
example {α : Type} [DecidableEq α] (a : α) (s t u : Finset α) (hut : ∀ y, y ∈ u → y = a ∨ y ∈ t) :
    s \ t ⊆ insert a (s \ u) := by
  intro y hy
  have h := hut y
  simp only [Finset.mem_sdiff, Finset.mem_insert] at hy h ⊢
  tauto

/-! ### R35. `Finset.card_insert_le` · `(insert a s).card ≤ s.card + 1` · context gains `h2` -/
example {α : Type} [DecidableEq α] (a : α) (s : Finset α) (G : Prop)
    (g : (insert a s).card ≤ s.card + 1 → G) : G := by
  have h2 := Finset.card_insert_le a s
  exact g h2

/-! ## Inserting, then erasing, the same page -/

/-! ### R36. `simp at h1` · context: `h1` simplified (`[a] ++ l` → `a :: l`, `[].length` → `0`,
`∅ ∪ s` → `s`, `s \ ∅` → `s`, `n + 1 ≤ m` → `n < m`); `simpa using h` proves a goal from `h`
once both are simplified -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (s : Finset α)
    (h1 : (a :: l).length + 0 ≤ (∅ ∪ s).card) : l.length < s.card := by
  simp at h1
  exact h1

/-! ### R37. `Finset.mem_insert_self` · `a ∈ insert a s` -/
example {α : Type} [DecidableEq α] (a : α) (s : Finset α) : a ∈ insert a s := by
  exact Finset.mem_insert_self a s

/-! ### R38. `Finset.card_erase_add_one` · `a ∈ s → (s.erase a).card + 1 = s.card` · context gains `h2` -/
example {α : Type} [DecidableEq α] (a : α) (s : Finset α) (ha : a ∈ s) (G : Prop)
    (g : (s.erase a).card + 1 = s.card → G) : G := by
  have h2 := Finset.card_erase_add_one ha
  exact g h2

/-! ### R39. `Finset.erase_insert_eq_erase` · `(insert a s).erase a = s.erase a` -/
example {α : Type} [DecidableEq α] (a : α) (s : Finset α) (P : Finset α → Prop)
    (h : P (s.erase a)) : P ((insert a s).erase a) := by
  rw [Finset.erase_insert_eq_erase]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A prefix that fits survives `take` (R1, R2), then the leftover count -/
example (A R : List ℕ) : (A ++ R).take (A.length + 2) = A ++ R.take 2 := by
  rw [List.take_append]
  rw [List.take_of_length_le (by omega)]
  rw [Nat.add_sub_cancel_left]

/-! ### W2. Erasing a page keeps the prefix shape, whichever side the page is on (R4, R8) -/
example {α : Type} [DecidableEq α] (a : α) (A R : List α) (ha : a ∈ A) :
    ∃ R', (A ++ R).erase a = A.erase a ++ R' := by
  refine ⟨R, ?_⟩
  rw [List.erase_append_left _ ha]

example {α : Type} [DecidableEq α] (a : α) (A R : List α) (ha : a ∉ A) :
    ∃ R', (A ++ R).erase a = A ++ R' := by
  refine ⟨R.erase a, ?_⟩
  rw [List.erase_append_right _ ha]

/-! ### W3. Induction for every start state, and an `if` cost per request (R9, R10, R22, R26, R27)
The unbounded cache misses at most once per request, from ANY `seen`: the statement starts with
`∀ seen`, so `ih` applies to the state after the first request, `x :: seen`. -/
example (σ : List ℕ) : ∀ seen : List ℕ, coldMisses seen σ ≤ σ.length := by
  induction σ with | nil => ?_ | cons x σ ih => ?_
  · intro seen
    simp [coldMisses]
  intro seen
  have := ih (x :: seen)
  rw [coldMisses, List.length_cons]
  split_ifs <;> omega

/-! ### W4. What a permutation keeps: length, no repeats, set of elements (R6, R7, R21, R19) -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (ha : a ∈ l) (hl : l.Nodup) :
    (a :: l.erase a).length = l.length ∧ (a :: l.erase a).Nodup ∧
      (a :: l.erase a).toFinset = l.toFinset := by
  have hp := List.perm_cons_erase ha
  refine ⟨?_, ?_, ?_⟩
  · rw [← hp.length_eq]
  · exact hp.nodup hl
  · rw [← List.toFinset_eq_of_perm _ _ hp]

end H186Guide
