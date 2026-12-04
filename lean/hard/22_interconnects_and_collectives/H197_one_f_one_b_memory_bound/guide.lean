/- Guide for H197 (1F1B: a valid pipeline order with at most p − s activations in flight).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (lists of `Bool`, a bracket depth,
blocks of lists, a shifted range).
Assumed: Lean basics.
-/
import Mathlib

namespace H197Guide

/-! # Part R · Reference entries -/

/-! ## Counting and casts -/

/-! ### R1. `List.countP_append` · goal: a count over `l₁ ++ l₂` → the sum of two counts -/
example {α : Type} (p : α → Bool) (l₁ l₂ : List α) (P : ℕ → Prop)
    (h : P (l₁.countP p + l₂.countP p)) : P ((l₁ ++ l₂).countP p) := by
  rw [List.countP_append]
  exact h

/-! ### R2. `push_cast` · goal: casts ℕ → ℤ moved inward, `↑(a + b)` → `↑a + ↑b` -/
example (a b : ℕ) (P : ℤ → Prop) (h : P ((a : ℤ) + (b : ℤ))) : P ((a + b : ℕ) : ℤ) := by
  push_cast
  exact h

/-! ## Lists built from `List.range` -/

/-! ### R3. `List.range_succ`, `List.flatMap_append` · goal: peel the last index off a flatMap
A flatMap over `[n]` is `f n ++ []`. When `f n` is a written-out list such as `[x, y]`, that is
`[x, y]` by definition, so `rfl` closes it (for an unknown `f`, use `simp`). -/
example {β : Type} (f : ℕ → List β) (n : ℕ) (P : List β → Prop)
    (h : P ((List.range n).flatMap f ++ [n].flatMap f)) : P ((List.range (n + 1)).flatMap f) := by
  rw [List.range_succ]
  rw [List.flatMap_append]
  exact h

example {β : Type} (g : ℕ → β) (n : ℕ) : [n].flatMap (fun k => [g k, g k]) = [g n, g n] := by rfl

/-! ## Induction and splitting -/

/-! ### R4. `induction r with | zero => … | succ r ih => …` · goal list: the case `0` and the step
A hypothesis that mentions `r` (`hq : Q r`) is carried into both cases, and the induction hypothesis
gets it as a premise: `ih : Q r → P r`. -/
example (P Q : ℕ → Prop) (h0 : Q 0 → P 0) (hs : ∀ r, (Q r → P r) → Q (r + 1) → P (r + 1))
    (r : ℕ) (hq : Q r) : P r := by
  induction r with
  | zero => ?_
  | succ r ih => ?_
  · exact h0 hq
  · exact hs r ih hq

/-! ### R5. `obtain ⟨h₁, h₂⟩ := h` · context: `h : A ∧ B` → two hypotheses -/
example (A : Prop) (B : ℕ → Prop) (G : Prop) (h : A ∧ ∀ j, B j) (g : A → (∀ j, B j) → G) : G := by
  obtain ⟨h0, hj⟩ := h
  exact g h0 hj

/-! ### R6. `refine ⟨?_, fun j => ?_⟩` · goal `A ∧ ∀ j, B j` → `A`, and `B j` with `j` in the context
`refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩` gives the witnesses of `(∃ i, Q i) ∧ ∃ i, R i` in the same way. -/
example (A : Prop) (B : ℕ → Prop) (ha : A) (hb : ∀ j, B j) : A ∧ ∀ j, B j := by
  refine ⟨?_, fun j => ?_⟩
  · exact ha
  · exact hb j

/-! ## Prefixes: `List.take` -/

/-! ### R7. `List.take_append`, `List.length_append` · goal: a prefix of `l₁ ++ l₂` → two prefixes
The second `take` gets what is left of `j` after `l₁`: `j - l₁.length` (ℕ subtraction, so 0 when
the prefix ends inside `l₁`). -/
example {α : Type} (l₁ l₂ : List α) (j : ℕ) (P : List α → Prop)
    (h : P (l₁.take j ++ l₂.take (j - l₁.length))) : P ((l₁ ++ l₂).take j) := by
  rw [List.take_append]
  exact h

example {α : Type} (l₁ l₂ : List α) (P : ℕ → Prop) (h : P (l₁.length + l₂.length)) :
    P (l₁ ++ l₂).length := by
  rw [List.length_append]
  exact h

/-! ### R8. `by_cases h : Q` · goal list: one goal with `h : Q`, one with `h : ¬Q` -/
example (a b : ℕ) (G : Prop) (h1 : a ≤ b → G) (h2 : ¬a ≤ b → G) : G := by
  by_cases hle : a ≤ b
  · exact h1 hle
  · exact h2 hle

/-! ### R9. `Nat.sub_eq_zero_of_le` · `a ≤ b → a - b = 0` · goal: `a - b` → `0` -/
example (a b : ℕ) (hab : a ≤ b) (P : ℕ → Prop) (h : P 0) : P (a - b) := by
  rw [Nat.sub_eq_zero_of_le hab]
  exact h

/-! ### R10. `List.take_of_length_le` · `l.length ≤ i → l.take i = l` · goal: a too-long prefix → `l`
Write `rw [List.take_of_length_le (by omega)]` to prove the length side goal on the spot. -/
example {α : Type} (l : List α) (i : ℕ) (hi : l.length ≤ i) (P : List α → Prop) (h : P l) :
    P (l.take i) := by
  rw [List.take_of_length_le hi]
  exact h

/-! ### R11. `rcases e with _ | _ | i` · goal list: a natural number `e` is `0`, `1`, or `i + 2`
`e` may be any expression of type `ℕ`, such as `a - b`; every copy of it in the goal is replaced. -/
example (a b : ℕ) (P : ℕ → Prop) (h0 : P 0) (h1 : P 1) (h2 : ∀ i, P (i + 2)) : P (a - b) := by
  rcases a - b with _ | _ | i
  · exact h0
  · exact h1
  · exact h2 i

/-! ### R12. `simpa [lemmas] using h` · closes the goal: simplifies the goal and `h`, then they match -/
example {α : Type} (l : List α) (P : List α → Prop) (h : P l) : P (l ++ l.take 0) := by
  simpa using h

/-! ### R13. `omega` · closes linear arithmetic over ℕ and ℤ: `min`, ℕ subtraction, casts ℕ → ℤ
Applications it does not know (`f x`, `inflight l`) are unknowns, and it uses the hypotheses. -/
example (j w : ℕ) (x : ℤ) (h1 : -1 ≤ x) (h2 : j ≤ w → x = 0) (hw : 0 < w) :
    0 ≤ ((min j w : ℕ) : ℤ) + x := by
  omega

/-! ## Hypotheses and membership -/

/-! ### R14. `rw [e] at h ⊢` · context and goal: rewrite `h` and the goal in one step
`simp only [lemmas] at h ⊢` works the same way. -/
example (a b : ℕ) (hab : a = b) (P : ℕ → Prop) (h : P a) : P a := by
  rw [hab] at h ⊢
  exact h

/-! ### R15. `simp at h` · context: simplifies `h`; if `h` becomes `False`, the goal is closed -/
example (a b k : ℕ) (G : Prop) (h : k ∈ [a, b]) (g : k = a ∨ k = b → G) : G := by
  simp at h
  exact g h

example {α : Type} (x : α) (i : ℕ) (G : Prop) (h : x ∈ ([] : List α).take i) : G := by
  simp at h

/-! ### R16. `rcases List.mem_append.1 h with h | h` · goal list: `a ∈ l₁ ++ l₂` → `a ∈ l₁` or `a ∈ l₂` -/
example {α : Type} (a : α) (l₁ l₂ : List α) (G : Prop) (h : a ∈ l₁ ++ l₂) (g1 : a ∈ l₁ → G)
    (g2 : a ∈ l₂ → G) : G := by
  rcases List.mem_append.1 h with h | h
  · exact g1 h
  · exact g2 h

/-! ### R17. `List.mem_of_mem_take` · context: `a ∈ l.take i` gives `a ∈ l` -/
example {α : Type} (a : α) (l : List α) (i : ℕ) (G : Prop) (h : a ∈ l.take i) (g : a ∈ l → G) :
    G := by
  have h' := List.mem_of_mem_take h
  exact g h'

/-! ### R18. `List.mem_append_left`, `List.mem_append_right` · goal: `a ∈ l₁ ++ l₂` → `a ∈ l₁` (or `l₂`) -/
example {α : Type} (a : α) (l₁ l₂ : List α) (h : a ∈ l₁) : a ∈ l₁ ++ l₂ := by
  refine List.mem_append_left _ ?_
  exact h

example {α : Type} (a : α) (l₁ l₂ : List α) (h : a ∈ l₂) : a ∈ l₁ ++ l₂ := by
  refine List.mem_append_right _ ?_
  exact h

/-! ### R19. `List.mem_flatMap`, `List.mem_range` · goal: membership in a flatMap → a witness index -/
example {β : Type} (f : ℕ → List β) (b : β) (r k : ℕ) (hk : k < r) (hb : b ∈ f k) :
    b ∈ (List.range r).flatMap f := by
  simp only [List.mem_flatMap, List.mem_range]
  exact ⟨k, hk, hb⟩

/-! ## Permutations -/

/-! ### R20. `List.map_append`, `List.map_cons`, `List.map_nil` · goal: `map` pushed through `++` -/
example {α β : Type} (f : α → β) (l : List α) (a : α) (P : List β → Prop)
    (h : P (l.map f ++ [f a])) : P ((l ++ [a]).map f) := by
  simp only [List.map_append, List.map_cons, List.map_nil]
  exact h

/-! ### R21. `List.Perm.trans` · goal `l₁.Perm l₃` → `l₂.Perm l₃`, given `l₁.Perm l₂` -/
example {α : Type} (l₁ l₂ l₃ : List α) (h12 : l₁.Perm l₂) (h23 : l₂.Perm l₃) : l₁.Perm l₃ := by
  refine h12.trans ?_
  exact h23

/-! ### R22. `List.Perm.append_right`, `List.Perm.append_left` · a permutation inside `++`
`h.append_right t : (l₁ ++ t).Perm (l₂ ++ t)`; `List.Perm.append_left l` drops a common front. -/
example {α : Type} (l₁ l₂ t : List α) (h : l₁.Perm l₂) : (l₁ ++ t).Perm (l₂ ++ t) := by
  exact h.append_right t

example {α : Type} (l t₁ t₂ : List α) (h : t₁.Perm t₂) : (l ++ t₁).Perm (l ++ t₂) := by
  refine List.Perm.append_left l ?_
  exact h

/-! ### R23. `List.append_assoc` · goal: `a ++ b ++ c` (grouped left) → `a ++ (b ++ c)`
`rw [← List.append_assoc]` regroups to the left. -/
example {α : Type} (a b c : List α) (P : List α → Prop) (h : P (a ++ (b ++ c))) :
    P (a ++ b ++ c) := by
  simp only [List.append_assoc]
  exact h

/-! ### R24. `List.perm_middle` · `(l₁ ++ a :: l₂).Perm (a :: (l₁ ++ l₂))` · closes the goal
`[a, b]` is `a :: [b]` and `[a] ++ l` is `a :: l`, so `exact` accepts these forms too. -/
example {α : Type} (a b : α) (l : List α) : (l ++ [a, b]).Perm ([a] ++ (l ++ [b])) := by
  exact List.perm_middle

/-! ### R25. `List.range_add`, `List.map_map` · goal: split `range (a + b)`; fuse two maps -/
example (a b : ℕ) (P : List ℕ → Prop) (h : P (List.range a ++ (List.range b).map (fun x => a + x))) :
    P (List.range (a + b)) := by
  rw [List.range_add]
  exact h

example {α β γ : Type} (f : α → β) (g : β → γ) (l : List α) (P : List γ → Prop)
    (h : P (l.map (g ∘ f))) : P ((l.map f).map g) := by
  simp only [List.map_map]
  exact h

/-! ### R26. `List.perm_append_comm` · `(l₁ ++ l₂).Perm (l₂ ++ l₁)` · closes the goal -/
example {α : Type} (l₁ l₂ : List α) : (l₁ ++ l₂).Perm (l₂ ++ l₁) := by
  exact List.perm_append_comm

/-! ## Arithmetic facts and naming -/

/-! ### R27. `min_le_right` · `min a b ≤ b` · context gains the fact -/
example (a b : ℕ) (G : Prop) (g : min a b ≤ b → G) : G := by
  have hle : min a b ≤ b := min_le_right _ _
  exact g hle

/-! ### R28. `Nat.add_sub_cancel'`, `Nat.sub_add_cancel` · `w ≤ m →` `w + (m - w) = m`, `m - w + w = m`
`rwa [...] at h` rewrites `h`, then closes the goal with it. -/
example (w m : ℕ) (hwm : w ≤ m) (P : ℕ → ℕ → Prop) (h : P (w + (m - w)) (m - w + w)) : P m m := by
  rw [Nat.add_sub_cancel' hwm] at h
  rw [Nat.sub_add_cancel hwm] at h
  exact h

/-! ### R29. `rcases Nat.eq_zero_or_pos m with rfl | hm` · goal list: `m` replaced by `0`, or `hm : m > 0` -/
example (m : ℕ) (P : ℕ → Prop) (h0 : P 0) (hpos : 0 < m → P m) : P m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact h0
  · exact hpos hm

/-! ### R30. `unfold d` · goal: the name `d` → its body, so `omega` can see the `min` -/
def capped (n : ℕ) : ℕ := min n 3

example (n : ℕ) (hn : 0 < n) : 0 < capped n := by
  unfold capped
  omega

/-! ### R31. `generalize e = x at *` · goal and context: every `e` becomes a new variable `x`
`generalize hx : e = x at *` also keeps `hx : e = x`. -/
example (f : ℕ → ℕ) (n : ℕ) (h : f n ≤ 3) : f n + 1 ≤ 4 := by
  generalize f n = x at *
  omega

example (n : ℕ) (h : n - 1 ≤ 3) : n - 1 < 5 := by
  generalize hx : n - 1 = x at *
  omega

/-! ### R32. `by_contra h` · goal `Q` → `False`, with `h : ¬Q` in the context -/
example (a b : ℕ) (g : ¬a < b → False) : a < b := by
  by_contra hab
  exact g hab

/-! ## Closed forms on `map` over `range` -/

/-! ### R33. `List.map_take` (right to left), `List.take_range` · goal: a prefix of a mapped range -/
example {β : Type} (f : ℕ → β) (n j : ℕ) (P : List β → Prop) (h : P ((List.range (min j n)).map f)) :
    P (((List.range n).map f).take j) := by
  rw [← List.map_take]
  rw [List.take_range]
  exact h

/-! ### R34. `List.countP_map`, `Function.comp_def` · goal: a count over `l.map f` → a count over `l` -/
example {α β : Type} (p : β → Bool) (f : α → β) (l : List α) (P : ℕ → Prop)
    (h : P (l.countP fun a => p (f a))) : P ((l.map f).countP p) := by
  rw [List.countP_map]
  rw [Function.comp_def]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! Lists of brackets: `true` opens, `false` closes; `depth` is opens minus closes. `trip r` is `r`
blocks "open, open, close". These are not the exercise's ops, and the statements are not its
theorems: each W shows how some entries chain, on another list and another claim. -/
def depth (l : List Bool) : ℤ := (l.countP id : ℤ) - (l.countP not : ℤ)

def trip (r : ℕ) : List Bool := (List.range r).flatMap fun _ => [true, true, false]

/-! ### W1. One more block adds its opens to the count: R3 and R1 in one `simp only`, then R2
The last block is a written-out list, so its count is `2` by definition and `rfl` closes the goal. -/
example (r : ℕ) : ((trip (r + 1)).countP id : ℤ) = (trip r).countP id + 2 := by
  simp only [trip, List.range_succ, List.flatMap_append, List.countP_append]
  push_cast
  rfl

/-! ### W2. Past a balanced list, a four-op tail stays at depth 0 to 2: R7, R10, R11, R13
No induction and no inside/outside split here: `hj` says the prefix already covers `l`. A tail of four
ops leaves five cases for `j - l.length` (0, 1, 2, 3, or ≥ 4); `simp … at hl ⊢` unfolds `depth` in the
goal and in `hl`, so `omega` sees the counts of `l` on both sides. -/
example (l : List Bool) (hl : depth l = 0) (j : ℕ) (hj : l.length ≤ j) :
    0 ≤ depth ((l ++ [true, true, false, false]).take j) ∧
      depth ((l ++ [true, true, false, false]).take j) ≤ 2 := by
  rw [List.take_append, List.take_of_length_le hj]
  rcases j - l.length with _ | _ | _ | _ | i <;> simp [depth, List.countP_append] at hl ⊢ <;> omega

/-! ### W3. Swap the first two blocks and the last two at once: R23, R21, R22, R26 -/
example {α : Type} (a b c d : List α) : (a ++ (b ++ (c ++ d))).Perm (b ++ a ++ (d ++ c)) := by
  rw [← List.append_assoc]
  refine (List.perm_append_comm.append_right _).trans ?_
  exact List.Perm.append_left _ List.perm_append_comm

/-! ### W4. A member of a prefix of a mapped range is bounded: R33 in `h`, R15, R13 -/
example (n j y : ℕ) (h : y ∈ ((List.range n).map (· + 3)).take j) : y < j + 3 := by
  rw [← List.map_take, List.take_range] at h
  simp at h
  omega

end H197Guide
