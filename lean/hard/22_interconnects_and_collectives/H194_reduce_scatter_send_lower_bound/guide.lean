/- Guide for H194 (Reduce-scatter: every node must send n−1 chunks).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a 6-register `mov` machine, a
list of readings above a threshold, a set of required labels, a cast of a ℕ bound).
Assumed: Lean basics.
-/
import Mathlib

namespace H194Guide

/-! # Part R · Reference entries -/

/-! ## One message: unfolding, `if` and `∨` in a hypothesis -/

/-! ### R1. `unfold d at h` · hypothesis `h`: the name `d` → its body
If the body is `fun x => …` and `d` is applied, `unfold` also substitutes the arguments. -/
def pick (a b : ℕ) : ℕ → ℕ := fun x => if x = 0 then a else b

example (a b x y : ℕ) (P : ℕ → Prop) (hy : pick a b x = y) (h : (if x = 0 then a else b) = y → P y) :
    P y := by
  unfold pick at hy
  exact h hy

/-! ### R2. `split_ifs at h with hd` · goal list: the `if` in hypothesis `h` → two goals; context
gains `hd : Q` in the first and `hd : ¬Q` in the second, and `h` keeps only that branch -/
example (Q : Prop) [Decidable Q] (a b : ℕ) (G : Prop) (h : (if Q then a else b) = 3)
    (h1 : Q → a = 3 → G) (h2 : ¬Q → b = 3 → G) : G := by
  split_ifs at h with hd
  · exact h1 hd h
  · exact h2 hd h

/-! ### R3. `Finset.mem_union` · `a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t` · hypothesis (with `rw … at h`) -/
example {α : Type} [DecidableEq α] (a : α) (s t : Finset α) (G : Prop) (h : a ∈ s ∪ t)
    (k : a ∈ s ∨ a ∈ t → G) : G := by
  rw [Finset.mem_union] at h
  exact k h

/-! ### R4. `rcases h with h | h` · goal list: `h : A ∨ B` → two goals, one with `h : A`, one with
`h : B` -/
example (A B G : Prop) (h : A ∨ B) (ha : A → G) (hb : B → G) : G := by
  rcases h with h | h
  · exact ha h
  · exact hb h

/-! ### R5. `exact Or.inl h` / `exact Or.inr h` · closes `A ∨ B` from `h : A` (left) or `h : B`
(right) -/
example (A B : Prop) (h : A) : A ∨ B := by
  exact Or.inl h

example (A B : Prop) (h : B) : A ∨ B := by
  exact Or.inr h

/-! ### R6. `hd.1`, `hd.2` and `⟨h₁, h₂, h₃⟩` · from `hd : A ∧ B`, `hd.1 : A` and `hd.2 : B`;
`⟨h₁, h₂, h₃⟩` builds `A ∧ B ∧ C` (that is `A ∧ (B ∧ C)`) from its three parts, written flat -/
example (A B C : Prop) (hd : A ∧ B) (h : C) : A ∧ B ∧ C := by
  exact ⟨hd.1, hd.2, h⟩

/-! ## A whole trace, from its end: snoc induction and witnesses -/

/-! ### R7. `induction l using List.reverseRecOn generalizing w with` · goal list: one goal for
`[]`, one for `l ++ [x]` (the list with LAST element `x`). With `generalizing w`, `ih` holds for
EVERY `w`, and every hypothesis that mentions `w` moves into `ih` with it.
Arms `?_` leave both cases as goals, so the infoview shows them. -/
example {α : Type} (P : List α → ℕ → Prop) (hnil : ∀ w, P [] w)
    (hsnoc : ∀ l x, (∀ w, P l w) → ∀ w, P (l ++ [x]) w) (l : List α) (w : ℕ) : P l w := by
  induction l using List.reverseRecOn generalizing w with
  | nil => ?_
  | append_singleton l x ih => ?_
  · exact hnil w
  · exact hsnoc l x ih w

/-! ### R8. `Finset.mem_singleton` · `a ∈ {b} ↔ a = b` · hypothesis or goal (`simp` applies it by
itself) -/
example {α : Type} (a b : α) (G : Prop) (h : a ∈ ({b} : Finset α)) (k : a = b → G) : G := by
  rw [Finset.mem_singleton] at h
  exact k h

/-! ### R9. `exact absurd h hn` · closes ANY goal from `h : A` and `hn : ¬A`
A hypothesis `hw : w ≠ u` is `¬(w = u)`; from `hu : u = w`, `hu.symm : w = u` matches it. -/
example {α : Type} (u w : α) (G : Prop) (hu : u = w) (hw : w ≠ u) : G := by
  exact absurd hu.symm hw

/-! ### R10. `List.foldl_concat` · `(l ++ [x]).foldl f b = f (l.foldl f b) x` · goal or
hypothesis: the last element is applied to the fold of the rest -/
example {α β : Type} (f : β → α → β) (b : β) (x : α) (l : List α) (P : β → Prop)
    (h : P (f (l.foldl f b) x)) : P ((l ++ [x]).foldl f b) := by
  rw [List.foldl_concat]
  exact h

/-! ### R11. `rcases e with h | ⟨hb, hc, h⟩` · goal list: a proof `e` of `A ∨ (B ∧ C ∧ D)` (a
lemma applied to its arguments) → two goals; the pattern also splits both `∧` of the right side -/
example (A B C D G : Prop) (e : A ∨ (B ∧ C ∧ D)) (ha : A → G) (hbcd : B → C → D → G) : G := by
  rcases e with h | ⟨hb, hc, h⟩
  · exact ha h
  · exact hbcd hb hc h

/-! ### R12. `obtain ⟨x, hx, h₁, h₂, h₃⟩ := e` · context: from `e : ∃ x ∈ l, A x ∧ B x ∧ C x`, the
witness `x` and its four facts. `∃ x ∈ l, …` is `∃ x, x ∈ l ∧ …`, so the pattern is flat. -/
example {α : Type} (l : List α) (A B C : α → Prop) (G : Prop) (e : ∃ x ∈ l, A x ∧ B x ∧ C x)
    (k : ∀ x, x ∈ l → A x → B x → C x → G) : G := by
  obtain ⟨x, hx, h₁, h₂, h₃⟩ := e
  exact k x hx h₁ h₂ h₃

/-! ### R13. `List.mem_append_left` · `a ∈ s → a ∈ s ++ t` · a term: a member of `s` is a member of
any longer list `s ++ t`. Write `List.mem_append_left _ hx`; Lean finds `t` from the goal. -/
example {α : Type} (a : α) (s t : List α) (hx : a ∈ s) : a ∈ s ++ t := by
  exact List.mem_append_left _ hx

/-! ### R14. `List.mem_append_right` and `List.mem_singleton_self` · a term for `a ∈ l ++ [a]`:
`List.mem_singleton_self a : a ∈ [a]`, and `List.mem_append_right l h : a ∈ l ++ t` from `h : a ∈ t`. -/
example {α : Type} (a : α) (l : List α) : a ∈ l ++ [a] := by
  exact List.mem_append_right _ (List.mem_singleton_self a)

/-! ### R15. `exact ⟨x, hx, h₁, h₂, h₃⟩` · closes `∃ x ∈ l, A x ∧ B x ∧ C x` with a witness and its
facts (the same flat shape as R12) -/
example {α : Type} (l : List α) (A B C : α → Prop) (x : α) (hx : x ∈ l) (h₁ : A x) (h₂ : B x)
    (h₃ : C x) : ∃ y ∈ l, A y ∧ B y ∧ C y := by
  exact ⟨x, hx, h₁, h₂, h₃⟩

/-! ### R16. `by_cases hs : Q` · goal list: one goal → two; context gains `hs : Q` in the first
and `hs : ¬Q` in the second -/
example (Q G : Prop) (h1 : Q → G) (h2 : ¬Q → G) : G := by
  by_cases hs : Q
  · exact h1 hs
  · exact h2 hs

/-! ## Every other chunk: subsets and membership -/

/-! ### R17. `intro c hc` · goal `s ⊆ t` (finite sets) → context gains `c` and `hc : c ∈ s`; goal
`c ∈ t`. `⊆` on `Finset` means "every member of `s` is a member of `t`". -/
example {α : Type} (s t : Finset α) (k : ∀ c, c ∈ s → c ∈ t) : s ⊆ t := by
  intro c hc
  exact k c hc

/-! ### R18. `Finset.mem_erase` · `a ∈ s.erase b ↔ a ≠ b ∧ a ∈ s` · hypothesis or goal
`s.erase b` is `s` without `b`. -/
example {α : Type} [DecidableEq α] (a b : α) (s : Finset α) (G : Prop) (h : a ∈ s.erase b)
    (k : a ≠ b ∧ a ∈ s → G) : G := by
  rw [Finset.mem_erase] at h
  exact k h

/-! ### R19. `Finset.mem_univ` · `a ∈ Finset.univ` · a term: every element of a finite type is in
`univ` -/
example (n : ℕ) (a : Fin n) : a ∈ (Finset.univ : Finset (Fin n)) := by
  exact Finset.mem_univ a

/-! ### R20. `List.mem_toFinset` · `a ∈ l.toFinset ↔ a ∈ l` · goal: membership in the set of a
list's entries → membership in the list -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (h : a ∈ l) : a ∈ l.toFinset := by
  rw [List.mem_toFinset]
  exact h

/-! ### R21. `List.mem_map` · `b ∈ l.map f ↔ ∃ a ∈ l, f a = b` · goal: membership in a mapped list
→ a witness in the original list -/
example {α β : Type} (f : α → β) (l : List α) (b : β) (h : ∃ a ∈ l, f a = b) : b ∈ l.map f := by
  rw [List.mem_map]
  exact h

/-! ### R22. `List.mem_filter` · `x ∈ l.filter p ↔ x ∈ l ∧ p x = true` · goal (with `rw`), or as
a term: `List.mem_filter.mpr ⟨hx, hp⟩` proves the membership from its two halves -/
example {α : Type} (p : α → Bool) (l : List α) (x : α) (hx : x ∈ l) (hp : p x = true) :
    x ∈ l.filter p := by
  rw [List.mem_filter]
  exact ⟨hx, hp⟩

example {α : Type} (p : α → Bool) (l : List α) (x : α) (hx : x ∈ l) (hp : p x = true) :
    x ∈ l.filter p := by
  exact List.mem_filter.mpr ⟨hx, hp⟩

/-! ### R23. `simp [hs, hd]` · closes a filter guard `decide (a = b ∧ c ≠ b) = true` from
`hs : a = b` and `hd : c ≠ b`
A filter `l.filter (fun m => m.f = u ∧ m.g ≠ u)` tests `decide (m.f = u ∧ m.g ≠ u) = true`:
`decide` turns the statement into a `Bool`. -/
example {α : Type} [DecidableEq α] (a b c : α) (hs : a = b) (hd : c ≠ b) :
    decide (a = b ∧ c ≠ b) = true := by
  simp [hs, hd]

/-! ## Counting: a list is at least as long as its set of entries -/

/-! ### R24. `List.toFinset_card_le` · `#l.toFinset ≤ l.length` · a term: duplicates count once in
the set. `#s` is `s.card`, the number of elements. -/
example {α : Type} [DecidableEq α] (l : List α) : l.toFinset.card ≤ l.length := by
  exact List.toFinset_card_le l

/-! ### R25. `List.length_map` · `(l.map f).length = l.length` · goal or hypothesis -/
example {α β : Type} (f : α → β) (l : List α) (P : ℕ → Prop) (h : P l.length) :
    P (l.map f).length := by
  rw [List.length_map]
  exact h

/-! ### R26. `Finset.card_le_card` · `s ⊆ t → #s ≤ #t` · a term: a subset has at most as many
elements -/
example {α : Type} (s t : Finset α) (h : s ⊆ t) : s.card ≤ t.card := by
  exact Finset.card_le_card h

/-! ### R27. `Finset.card_erase_of_mem` · `a ∈ s → #(s.erase a) = #s - 1` · goal or hypothesis,
given the proof that `a` is a member -/
example {α : Type} [DecidableEq α] (a : α) (s : Finset α) (ha : a ∈ s) (P : ℕ → Prop)
    (h : P (s.card - 1)) : P (s.erase a).card := by
  rw [Finset.card_erase_of_mem ha]
  exact h

/-! ### R28. `Finset.card_fin` · `#(univ : Finset (Fin n)) = n` · goal or hypothesis -/
example (n : ℕ) (P : ℕ → Prop) (h : P n) : P (Finset.univ : Finset (Fin n)).card := by
  rw [Finset.card_fin]
  exact h

/-! ### R29. `omega` · closes a goal of linear arithmetic over ℕ or ℤ, using the hypotheses
It knows that ℕ subtraction stops at 0. It treats every other expression, `#s` or a list length,
as an unknown number. -/
example (a b c : ℕ) (h1 : a - 1 ≤ b) (h2 : b ≤ c) : a - 1 ≤ c := by
  omega

/-! ## From a count to bytes: casts into ℚ -/

/-! ### R30. `exact_mod_cast h` · closes a goal that is `h` with casts `(↑a : ℚ)` added -/
example (a b : ℕ) (h : a ≤ b + 1) : (a : ℚ) ≤ b + 1 := by
  exact_mod_cast h

/-! ### R31. `apply mul_le_mul_of_nonneg_right` · `b ≤ c → 0 ≤ a → b * a ≤ c * a` · goal list:
the product inequality → its two premises -/
example (b c a : ℚ) (h1 : b ≤ c) (h2 : 0 ≤ a) : b * a ≤ c * a := by
  apply mul_le_mul_of_nonneg_right
  · exact h1
  · exact h2

/-! ### R32. `linarith` · closes a linear inequality over ℚ or ℝ from the hypotheses -/
example (x y : ℚ) (h : x ≤ y + 1) : x - 1 ≤ y := by
  linarith

/-! ### R33. `positivity` · closes `0 ≤ e` or `0 < e` by the shape of `e`; for a variable it
looks for a hypothesis `0 ≤ x` -/
example (M : ℚ) (k : ℕ) (hM : 0 ≤ M) : 0 ≤ M / k := by
  positivity

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A 6-register `mov` machine: every register ends holding some register's start value
`movStep r p` copies register `p.1` into register `p.2`. Following a value back crosses from
register `w` to register `p.1`, so `ih` is needed at another register: generalize `w` (R7), peel
the last move (R10), unfold it (R1) and split its `if` (R2). -/
def movStep (r : Fin 6 → ℕ) (p : Fin 6 × Fin 6) : Fin 6 → ℕ := fun w => if w = p.2 then r p.1 else r w

example (r₀ : Fin 6 → ℕ) (tr : List (Fin 6 × Fin 6)) (w : Fin 6) :
    ∃ v, tr.foldl movStep r₀ w = r₀ v := by
  induction tr using List.reverseRecOn generalizing w with
  | nil => exact ⟨w, rfl⟩
  | append_singleton l p ih => ?_
  rw [List.foldl_concat]
  unfold movStep
  split_ifs with hd
  · exact ih p.1
  · exact ih w

/-! ### W2. Lifting a witness from `l` to `l ++ [a]` (R12, R13, R15)
A reading between 5 and 100 in `l` is still one after one more reading is appended. -/
example (l : List ℕ) (a : ℕ) (h : ∃ x ∈ l, 5 < x ∧ x ≠ 0 ∧ x < 100) :
    ∃ x ∈ l ++ [a], 5 < x ∧ x ≠ 0 ∧ x < 100 := by
  obtain ⟨x, hx, h₁, h₂, h₃⟩ := h
  exact ⟨x, List.mem_append_left _ hx, h₁, h₂, h₃⟩

/-! ### W3. Required labels force a long list (R26, R24, R25, R29)
If every label `0, 1, 2, 3` appears among the `f`-values of `l`, then `l` has at least 4 entries:
#(range 4) ≤ #(set of f-values) ≤ length of the f-values = length of l. -/
example (l : List ℕ) (f : ℕ → ℕ) (h : Finset.range 4 ⊆ (l.map f).toFinset) : 4 ≤ l.length := by
  have h1 := Finset.card_le_card h
  have h2 := List.toFinset_card_le (l.map f)
  rw [List.length_map] at h2
  rw [Finset.card_range] at h1
  omega

/-! ### W4. A ℕ bound with subtraction, moved into ℚ: drop the `-` first (R29, R30, R32) -/
example (a b : ℕ) (h : a - 3 ≤ b) : (a : ℚ) - 3 ≤ b := by
  have h1 : a ≤ b + 3 := by omega
  have h2 : (a : ℚ) ≤ b + 3 := by exact_mod_cast h1
  linarith

end H194Guide
