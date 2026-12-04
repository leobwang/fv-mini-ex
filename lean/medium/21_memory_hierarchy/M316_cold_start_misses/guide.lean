/- Guide for M316 (Cold-start misses: every new page costs a miss).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The induction entries use the relation `Route` below (routes along a set of roads, as in E167), NOT
the exercise's `Run`.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics, and E167 (the `Run` relation and the `Route` relation below).
-/
import Mathlib

namespace M316Guide

/-- `Route E a b n`: travelling along the roads `E` (a road is a pair `(from, to)`) leads from town
`a` to town `b` over `n` roads. `via` goes through an intermediate town `m`. -/
inductive Route (E : Finset (ℕ × ℕ)) : ℕ → ℕ → ℕ → Prop where
  | arrive (a : ℕ) : Route E a a 0
  | road {a b : ℕ} (hab : (a, b) ∈ E) : Route E a b 1
  | via {a m b n : ℕ} (ham : (a, m) ∈ E) (rest : Route E m b n) : Route E a b (n + 1)

/-! # Part R · Reference entries -/

/-! ## Rule induction: one goal per constructor -/

/-! ### R1. `induction h` for `h : Route E a b n` · goal list: one goal per constructor
The constructor's arguments arrive with inaccessible names (`a✝ m✝ ham✝`), and the recursive premise
`rest` brings the induction hypothesis `rest_ih✝`: the goal, for the shorter route. The old `a b n`
stay in the context but no longer occur in the goals. -/
example (E : Finset (ℕ × ℕ)) (a b n : ℕ) (h : Route E a b n) : a = b ∨ 0 < n := by
  induction h
  · omega
  · omega
  · omega

/-! ### R2. `rename_i a m b n ham rest ih` · context: the `✝` names of one case get real names
In `induction h with`, the alternative `| @via a m b n ham rest ih => …` names the same things at
once: `@` makes the implicit `{a m b n}` nameable too, then come the premises, then the IH (W1). -/
example (E : Finset (ℕ × ℕ)) (hE : ∀ x y, (x, y) ∈ E → x < y) (a b n : ℕ) (h : Route E a b n) :
    a + n ≤ b := by
  induction h
  · omega
  · rename_i hab
    have := hE _ _ hab
    omega
  rename_i a m b n ham rest ih
  have h1 : a < m := hE a m ham
  omega

/-! ## The pages of a list, minus a cache -/

/-! ### R3. `List.toFinset_cons` · goal: `(x :: l).toFinset` → `insert x l.toFinset` -/
example {α : Type} [DecidableEq α] (x : α) (l : List α) (P : Finset α → Prop)
    (h : P (insert x l.toFinset)) : P (x :: l).toFinset := by
  rw [List.toFinset_cons]
  exact h

/-! ### R4. `Finset.insert_sdiff_of_mem` · `x ∈ t → insert x s \ t = s \ t` · goal
Removing `t` also removes `x` when `x ∈ t`, so inserting it first changes nothing. -/
example {α : Type} [DecidableEq α] (x : α) (s t : Finset α) (hx : x ∈ t) (P : Finset α → Prop)
    (h : P (s \ t)) : P (insert x s \ t) := by
  rw [Finset.insert_sdiff_of_mem _ hx]
  exact h

/-! ## Proving `s ⊆ t` one element at a time -/

/-! ### R5. `intro y hy` on `s ⊆ t` · goal `s ⊆ t` → context gains `y`, `hy : y ∈ s`; goal `y ∈ t` -/
example {α : Type} (s t : Finset α) (h : ∀ y, y ∈ s → y ∈ t) : s ⊆ t := by
  intro y hy
  exact h y hy

/-! ### R6. `Finset.mem_sdiff` · goal: `y ∈ s \ t` → `y ∈ s ∧ y ∉ t` -/
example {α : Type} [DecidableEq α] (y : α) (s t : Finset α) (P : Prop → Prop)
    (h : P (y ∈ s ∧ y ∉ t)) : P (y ∈ s \ t) := by
  simp only [Finset.mem_sdiff]
  exact h

/-! ### R7. `Finset.mem_insert` · goal: `y ∈ insert x s` → `y = x ∨ y ∈ s` -/
example {α : Type} [DecidableEq α] (x y : α) (s : Finset α) (P : Prop → Prop)
    (h : P (y = x ∨ y ∈ s)) : P (y ∈ insert x s) := by
  simp only [Finset.mem_insert]
  exact h

/-! ### R8. `Finset.mem_erase` · goal: `y ∈ s.erase v` → `y ≠ v ∧ y ∈ s` -/
example {α : Type} [DecidableEq α] (v y : α) (s : Finset α) (P : Prop → Prop)
    (h : P (y ≠ v ∧ y ∈ s)) : P (y ∈ s.erase v) := by
  simp only [Finset.mem_erase]
  exact h

/-! ### R9. `tauto` · closes a goal that follows from the hypotheses by `∧`, `∨`, `¬`, `→` alone
It treats `y = x` and `y ∈ s` as unknown statements and tries every case. -/
example {α : Type} (x y : α) (s t : Finset α) (hy : (y = x ∨ y ∈ s) ∧ y ∉ t) :
    y = x ∨ (y ∈ s ∧ y ∉ t) := by
  tauto

/-! ## Counting -/

/-! ### R10. `Finset.card_le_card` · `s ⊆ t → s.card ≤ t.card` · context gains it -/
example {α : Type} (s t : Finset α) (hst : s ⊆ t) (G : Prop) (g : s.card ≤ t.card → G) : G := by
  have h1 := Finset.card_le_card hst
  exact g h1

/-! ### R11. `Finset.card_insert_le` · `(insert x s).card ≤ s.card + 1` · context gains it
Explicit arguments: the element first, then the set. -/
example {α : Type} [DecidableEq α] (x : α) (s : Finset α) (G : Prop)
    (g : (insert x s).card ≤ s.card + 1 → G) : G := by
  have h2 := Finset.card_insert_le x s
  exact g h2

/-! ### R12. `omega` with `.card` terms · closes linear ℕ arithmetic; each `s.card` is one unknown -/
example {α : Type} (s t u : Finset α) (c : ℕ) (h1 : s.card ≤ t.card) (h2 : t.card ≤ u.card + 1)
    (ih : u.card ≤ c) : s.card ≤ c + 1 := by
  omega

/-! ### R13. `simp` on the empty list · `[].toFinset` is `∅`, `∅ \ s` is `∅`, and `∅` has `card` 0 -/
example {α : Type} [DecidableEq α] (s : Finset α) (n : ℕ) :
    (([] : List α).toFinset \ s).card ≤ n := by
  simp

/-! ### R14. `rw [Finset.sdiff_empty] at h` · context: `h : P (s \ ∅)` → `h : P s` -/
example {α : Type} [DecidableEq α] (s : Finset α) (n : ℕ) (h : (s \ ∅).card ≤ n) :
    s.card ≤ n := by
  rw [Finset.sdiff_empty] at h
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Rule induction with named alternatives: R1 with R2's names, then R12 in each case
Roads only go up (`x < y`), so a route over `n` roads climbs at least `n`. -/
example (E : Finset (ℕ × ℕ)) (hE : ∀ x y, (x, y) ∈ E → x < y) (a b n : ℕ) (h : Route E a b n) :
    a + n ≤ b := by
  induction h with
  | arrive a => omega
  | @road a b hab =>
      have h1 : a < b := hE a b hab
      omega
  | @via a m b n ham rest ih =>
      have h1 : a < m := hE a m ham
      omega

/-! ### W2. Bound a count through a superset: R5–R9 for the subset, then R10, R11, R12
`insert x s \ t` lies inside `insert x (s \ t.erase x)`: an element is `x`, or it is in `s` and not
in `t`, hence not in `t.erase x`. -/
example {α : Type} [DecidableEq α] (x : α) (s t : Finset α) :
    (insert x s \ t).card ≤ (s \ t.erase x).card + 1 := by
  have hsub : insert x s \ t ⊆ insert x (s \ t.erase x) := by
    intro y hy
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hy ⊢
    tauto
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le x (s \ t.erase x)
  omega

/-! ### W3. Use a general bound at `∅`: `have`, then R14
A fact for every `t` gives the fact for `t = ∅`; `\ ∅` then has to be removed by hand. -/
example {α : Type} [DecidableEq α] (s : Finset α) (n : ℕ) (hgen : ∀ t : Finset α, (s \ t).card ≤ n) :
    s.card ≤ n := by
  have h1 := hgen ∅
  rw [Finset.sdiff_empty] at h1
  exact h1

end M316Guide
