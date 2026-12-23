/- Guide for H242 (The Abelian sandpile: every stabilization topples the same sites equally often).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. `G` is any
goal. A hypothesis `g` or `h…` used in the last line is only there to finish the example; it shows what the
state became.
Part W: worked combinations on objects that are NOT the exercise's (a stock counter, a bank account, sums).
Assumed: Lean basics.
-/
import Mathlib

namespace H242Guide

/-! # Part R · Reference entries -/

/-! ## Functions defined with `if` -/

/-! ### R1. `funext x` · goal `f = g` → context gains `x`, goal is `f x = g x` -/
example {α β : Type} (f g : α → β) (h : ∀ x, f x = g x) : f = g := by
  funext x
  exact h x

/-! ### R2. `unfold D` · goal: the name `D` → its body
Here `D` returns a function. Once it is applied to an argument `j`, the `fun` disappears too. -/
def restock (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ := fun j => if j = i then f j + 5 else f j
example (f : ℕ → ℕ) (i j : ℕ) (P : ℕ → Prop) (h : P (if j = i then f j + 5 else f j)) :
    P (restock f i j) := by
  unfold restock
  exact h

/-! ### R3. `split_ifs` · goal list: one goal per branch; the test, or its negation, enters the context
`split_ifs` names the tests `h✝`. `split_ifs with hc` names them for you. -/
example (c : Prop) [Decidable c] (a b : ℕ) (P : ℕ → Prop) (h1 : c → P a) (h2 : ¬c → P b) :
    P (if c then a else b) := by
  split_ifs with hc
  exact h1 hc
  exact h2 hc

/-! ### R4. `rw [if_neg hc]` · goal: an `if` whose test is false → its `else` branch (`if_pos`: `then`) -/
example (c : Prop) [Decidable c] (hc : ¬c) (a b : ℕ) (P : ℕ → Prop) (h : P b) :
    P (if c then a else b) := by
  rw [if_neg hc]
  exact h

/-! ### R5. `subst_vars` · context and goal: every hypothesis `x = y` between variables is used up -/
example (f : ℕ → ℕ) (x y : ℕ) (P : ℕ → Prop) (g : ∀ z, P (f z)) (h : x = y) : P (f x) := by
  subst_vars
  exact g _

/-! ### R6. `omega` · closes linear `=`, `≤`, `<` goals over `ℕ` and `ℤ`, from the context
`f x` counts as one unknown number, and `f x`, `f y` as two different ones, even when `x = y` is known.
Subtraction on `ℕ` is understood: `a - 2` is `0` when `a < 2`. -/
example (f : ℕ → ℕ) (x : ℕ) (h : 2 ≤ f x) : f x - 2 + 1 = f x + 1 - 2 := by
  omega

/-! A contradiction in the context closes any goal. -/
example (f : ℕ → ℕ) (x : ℕ) (G : Prop) (h1 : f x < 2) (h2 : 2 ≤ f x) : G := by
  omega

/-! ## Induction and case splits -/

/-! ### R7. `induction xs generalizing b` · goal list: one goal for `[]`, one for `x :: xs` with an IH
`generalizing b` makes the IH hold for EVERY `b`. Hypotheses about `b` become premises of the IH. -/
example {α : Type} (P : List α → ℕ → Prop) (h0 : ∀ b, P [] b)
    (hs : ∀ x xs, (∀ b, P xs b) → ∀ b, P (x :: xs) b) (xs : List α) (b : ℕ) : P xs b := by
  induction xs generalizing b with
  | nil => exact h0 b
  | cons x xs ih => exact hs x xs ih b

/-! R7, one goal at a time. Without `with`, the new names are inaccessible (`tail✝`). -/
example {α : Type} (P : List α → ℕ → Prop) (h0 : ∀ b, P [] b)
    (hs : ∀ x xs, (∀ b, P xs b) → ∀ b, P (x :: xs) b) (xs : List α) (b : ℕ) : P xs b := by
  induction xs generalizing b
  exact h0 _
  rename_i x xs ih
  exact hs x xs ih b

/-! ### R8. `cases l` · goal list: one goal for `[]`, one for `x :: l`; no IH -/
example {α : Type} (P : List α → Prop) (h0 : P []) (hs : ∀ x l, P (x :: l)) (l : List α) : P l := by
  cases l
  exact h0
  rename_i x l
  exact hs x l

/-! ### R9. `by_cases h : a = b` · goal list: one goal with `h : a = b`, one with `h : ¬a = b` -/
example (a b : ℕ) (G : Prop) (g1 : a = b → G) (g2 : ¬a = b → G) : G := by
  by_cases h : a = b
  exact g1 h
  exact g2 h

/-! ### R10. `rcases h with h | h` · goal list: one goal per side of `∨` -/
example (A B G : Prop) (g1 : A → G) (g2 : B → G) (h : A ∨ B) : G := by
  rcases h with h | h
  exact g1 h
  exact g2 h

/-! ## Using facts and definitions -/

/-! ### R11. `obtain ⟨h1, h2⟩ := h` · context: a conjunction → its parts
It works through a definition: `Pays b (x :: xs)` IS the conjunction `x ≤ b ∧ Pays (b - x) xs`. -/
def Pays : ℕ → List ℕ → Prop
  | _, [] => True
  | b, x :: xs => x ≤ b ∧ Pays (b - x) xs
example (b x : ℕ) (xs : List ℕ) (G : Prop) (g : x ≤ b → Pays (b - x) xs → G)
    (h : Pays b (x :: xs)) : G := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

/-! ### R12. `have h' : T := h a` · context gains `T`, written the way you want to read it
Lean accepts any `T` that equals the type of `h a` by unfolding definitions. `omega` and `rw` do not unfold,
so they need the unfolded form. -/
def Low (f : ℕ → ℕ) : Prop := ∀ i, f i < 9
example (f : ℕ → ℕ) (a : ℕ) (G : Prop) (g : f a < 9 → G) (h : Low f) : G := by
  have h' : f a < 9 := h a
  exact g h'

/-! ### R13. `have h := ih c hc` · context gains the IH at a value `c` that you choose
`hc` proves the premise of the IH for that `c`. -/
example (A B : ℕ → Prop) (c : ℕ) (G : Prop) (g : B c → G) (ih : ∀ b, A b → B b) (hc : A c) : G := by
  have h := ih c hc
  exact g h

/-! ### R14. `rw [← e] at h ⊢` · context and goal: the right side of `e` → its left side -/
example (a b : ℕ) (P Q : ℕ → Prop) (g : Q a → P a) (e : a = b) (h : Q b) : P b := by
  rw [← e] at h ⊢
  exact g h

/-! ### R15. `exact absurd h1 h2` · closes any goal, from `h1 : A` and `h2 : ¬A` -/
example (A G : Prop) (h1 : A) (h2 : ¬A) : G := by
  exact absurd h1 h2

/-! ## Members of a list -/

/-! ### R16. `List.mem_cons_self` · proves `a ∈ a :: l` -/
example {α : Type} (a : α) (l : List α) : a ∈ a :: l := by
  exact List.mem_cons_self

/-! ### R17. `List.mem_cons_of_mem b h` · from `h : a ∈ l`, proves `a ∈ b :: l`
With `apply`, the goal becomes the smaller claim. -/
example {α : Type} (a b : α) (l : List α) (h : a ∈ l) : a ∈ b :: l := by
  apply List.mem_cons_of_mem
  exact h

/-! ### R18. `rw [List.mem_cons] at h` · context: `a ∈ b :: l` → `a = b ∨ a ∈ l` -/
example {α : Type} (a b : α) (l : List α) (G : Prop) (g : a = b ∨ a ∈ l → G) (h : a ∈ b :: l) : G := by
  rw [List.mem_cons] at h
  exact g h

/-! ### R19. `cases h` for `h : a ∈ []` · closes the goal: the empty list has no member -/
example {α : Type} (a : α) (G : Prop) (h : a ∈ ([] : List α)) : G := by
  cases h

/-! ## Taking one element out of a list -/

/-! ### R20. `List.erase_cons_head` · goal: `(a :: l).erase a` → `l`
`l.erase a` is `l` without the FIRST `a`. The type needs a decidable `=`, as `ℕ` and `Fin n` have. -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (P : List α → Prop) (h : P l) :
    P ((a :: l).erase a) := by
  rw [List.erase_cons_head]
  exact h

/-! ### R21. `List.erase_cons_tail` · goal: `(b :: l).erase a` → `b :: l.erase a`, when `b` is not `a`
The lemma asks for `¬(b == a) = true`, with the Boolean test `==`. `(by simpa using hne)` makes it from
`hne : ¬b = a`. -/
example {α : Type} [DecidableEq α] (a b : α) (l : List α) (hne : ¬b = a) (P : List α → Prop)
    (h : P (b :: l.erase a)) : P ((b :: l).erase a) := by
  rw [List.erase_cons_tail (by simpa using hne)]
  exact h

/-! ### R22. `List.perm_cons_erase` · from `h : a ∈ l`: `l` is a rearrangement of `a :: l.erase a` -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (G : Prop)
    (g : l.Perm (a :: l.erase a) → G) (h : a ∈ l) : G := by
  have hp := List.perm_cons_erase h
  exact g hp

/-! ## Rearrangements and counting -/

/-! ### R23. `List.Perm.cons` · from `h : l.Perm m`: the same new head on both sides -/
example {α : Type} (a : α) (l m : List α) (G : Prop) (g : (a :: l).Perm (a :: m) → G)
    (h : l.Perm m) : G := by
  have h' := h.cons a
  exact g h'

/-! ### R24. `h1.trans h2`, `h.symm` · chain two rearrangements, or turn one around (also for `=`) -/
example {α : Type} (k l m : List α) (h1 : k.Perm l) (h2 : m.Perm l) : k.Perm m := by
  apply h1.trans
  exact h2.symm

/-! ### R25. `rw [h.count_eq a]` for `h : l.Perm m` · goal: `l.count a` → `m.count a` -/
example {α : Type} [DecidableEq α] (a : α) (l m : List α) (h : l.Perm m) (P : ℕ → Prop)
    (g : P (m.count a)) : P (l.count a) := by
  rw [h.count_eq a]
  exact g

/-! ### R26. `rw [List.count_cons]` · goal: `(b :: l).count a` → `l.count a + (1 if b is a, else 0)` -/
example {α : Type} [DecidableEq α] (a b : α) (l : List α) (P : ℕ → Prop)
    (h : P (l.count a + if b == a then 1 else 0)) : P ((b :: l).count a) := by
  rw [List.count_cons]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A function made of `if`s: R2, R3, R5, R6
Sell 3 pieces of product `i` from the stock `f`, then look at product `j`. -/
def sell (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ := fun j => if j = i then f j - 3 else f j
example (f : ℕ → ℕ) (i j : ℕ) (hi : 3 ≤ f i) :
    sell f i j + 3 = if j = i then f i else f j + 3 := by
  unfold sell
  split_ifs with hc
  subst_vars
  omega
  omega

/-! Without `hi` the pieces do not add up: subtraction on `ℕ` stops at 0. One piece, sell 3, add 3: 3 pieces. -/
example : sell (fun _ => 1) 0 0 + 3 = 3 := by
  unfold sell
  decide

/-! ### W2. An induction whose start value changes: R7, R11, R13, R6
`Pays b xs`: an account with balance `b` can pay the bills `xs` in order, and is never overdrawn. -/
example (b : ℕ) (xs : List ℕ) (h : Pays b xs) : xs.sum ≤ b := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := h
    have h3 := ih (b - x) h2
    rw [List.sum_cons]
    omega

/-! The `cons` goal of W2 as an example of its own. The IH is used at the NEW balance `b - x`. -/
example (b x : ℕ) (xs : List ℕ) (ih : ∀ b, Pays b xs → xs.sum ≤ b) (h : Pays b (x :: xs)) :
    (x :: xs).sum ≤ b := by
  obtain ⟨h1, h2⟩ := h
  have h3 := ih (b - x) h2
  rw [List.sum_cons]
  omega

/-! ### W3. Pull one element out of a list: R22, then a fact about rearrangements -/
example (a : ℕ) (l : List ℕ) (h : a ∈ l) : l.sum = a + (l.erase a).sum := by
  have hp := List.perm_cons_erase h
  rw [hp.sum_eq]
  rw [List.sum_cons]

end H242Guide
