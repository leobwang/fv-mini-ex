/- Guide for M293 (Count-min sketch never underestimates).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (sums, odd numbers, a cheapest price).
Assumed: Lean basics.
-/
import Mathlib

namespace M293Guide

/-! # Part R · Reference entries -/

/-! ## Induction on a list, with a start value that changes -/

/-! ### R1. `induction xs with` · goal → two goals (`nil`, `cons`); the `cons` goal gains `ih`
The goal keeps its `∀ b`, so `ih` holds for every `b`. `intro b` in each case comes afterwards.
The arms here are `?_`, so both goals stay open; in a proof you write tactics after `=>`. -/
example {α β : Type} (Q : List α → β → Prop) (xs : List α) (h0 : ∀ b, Q [] b)
    (h1 : ∀ x xs, (∀ b, Q xs b) → ∀ b, Q (x :: xs) b) : ∀ b, Q xs b := by
  induction xs with | nil => ?_ | cons x xs ih => ?_
  · intro b
    exact h0 b
  · intro b
    exact h1 x xs ih b

/-! ### R2. `rw [List.foldl_nil]` · goal: folding over `[]` → the start value -/
example {α β : Type} (f : β → α → β) (b : β) (P : β → Prop) (h : P b) : P (List.foldl f b []) := by
  rw [List.foldl_nil]
  exact h

/-! ### R3. `rw [List.foldl_cons]` · goal: folding over `x :: xs` → fold over `xs` from `f b x` -/
example {α β : Type} (f : β → α → β) (b : β) (x : α) (xs : List α) (P : β → Prop)
    (h : P (List.foldl f (f b x) xs)) : P (List.foldl f b (x :: xs)) := by
  rw [List.foldl_cons]
  exact h

/-! ### R4. `rw [List.countP_nil]`, `rw [add_zero]` · goal: nothing to count in `[]` -/
example {α : Type} (p : α → Bool) (n : ℕ) (P : ℕ → Prop) (h : P n) : P (n + List.countP p []) := by
  rw [List.countP_nil]
  rw [add_zero]
  exact h

/-! ### R5. `rw [List.countP_cons]` · goal: count over `x :: xs` → count over `xs`, plus 1 if `p x` -/
example {α : Type} (p : α → Bool) (x : α) (xs : List α) (P : ℕ → Prop)
    (h : P (List.countP p xs + if p x = true then 1 else 0)) : P (List.countP p (x :: xs)) := by
  rw [List.countP_cons]
  exact h

/-! ### R6. `rw [ih]` with `ih : ∀ b, …` · goal: `rw` picks the `b` that occurs in the goal -/
example {α β : Type} (F G : β → ℕ) (f : β → α → β) (b : β) (x : α) (P : ℕ → Prop)
    (ih : ∀ b, F b = G b) (h : P (G (f b x))) : P (F (f b x)) := by
  rw [ih]
  exact h

/-! ## Definitions and `if` -/

/-! ### R7. `unfold d` · goal: the defined name `d`, with its arguments, → its body -/
def bump (k : ℕ) (C : ℕ → ℕ) : ℕ → ℕ := fun j => if k = j then C j + 5 else C j
example (k j : ℕ) (C : ℕ → ℕ) (P : ℕ → Prop) (h : P (if k = j then C j + 5 else C j)) :
    P (bump k C j) := by
  unfold bump
  exact h

/-! ### R8. `decide_eq_true_eq` · goal: `decide q = true` → `q`; `simp only` also goes inside an `if` -/
example (q : Prop) [Decidable q] (a b : ℕ) (P : ℕ → Prop) (h : P (if q then a else b)) :
    P (if decide q = true then a else b) := by
  simp only [decide_eq_true_eq]
  exact h

/-! ### R9. `split_ifs` · goal → one goal per case; the context gains the condition or its negation -/
example (q : Prop) [Decidable q] (a b : ℕ) (P : ℕ → Prop) (h1 : q → P a) (h2 : ¬q → P b) :
    P (if q then a else b) := by
  split_ifs with hq
  · exact h1 hq
  · exact h2 hq

/-! ### R10. `omega` · closes a linear goal over `ℕ` or `ℤ`; other terms, such as `F j`, are unknowns -/
example (F : ℕ → ℕ) (j n : ℕ) : F j + 1 + n = F j + (n + 1) := by
  omega

/-! ### R11. `rw [zero_add]` · goal: `0 + n` → `n` -/
example (n : ℕ) (P : ℕ → Prop) (h : P n) : P (0 + n) := by
  rw [zero_add]
  exact h

/-! ## Minimum over a finite set, and counts -/

/-! ### R12. `apply Finset.le_inf'` · goal: `a ≤ minimum` → `a ≤` every value; then `intro i _` -/
example {ι : Type} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℕ) (a : ℕ) (h : ∀ i, a ≤ f i) :
    a ≤ S.inf' hS f := by
  apply Finset.le_inf'
  intro i _
  exact h i

/-! ### R13. `rw [List.count_eq_countP]` · goal: count of `a` → count of the items with `x == a` -/
example {α : Type} [DecidableEq α] (a : α) (xs : List α) (P : ℕ → Prop)
    (h : P (List.countP (fun x => x == a) xs)) : P (List.count a xs) := by
  rw [List.count_eq_countP]
  exact h

/-! ### R14. `apply List.countP_mono_left` · goal: count `≤` count → condition implies condition
Then `intro x hx hp` puts the item, its membership and the first condition into the context. -/
example {α : Type} (p q : α → Bool) (xs : List α) (h : ∀ x ∈ xs, p x = true → q x = true) :
    List.countP p xs ≤ List.countP q xs := by
  apply List.countP_mono_left
  intro x hx hp
  exact h x hx hp

/-! ### R15. `beq_iff_eq`, `decide_eq_true_eq` · Boolean test `= true` → proposition, in a hypothesis or goal -/
example {α : Type} [DecidableEq α] (a b : α) (q : Prop) [Decidable q] (h : a = b → q) :
    (a == b) = true → decide q = true := by
  intro hab
  rw [beq_iff_eq] at hab
  rw [decide_eq_true_eq]
  exact h hab

/-! ## Equality from two inequalities -/

/-! ### R16. `apply le_antisymm` · goal: `a = b` → two goals, `a ≤ b` and `b ≤ a` -/
example (a b : ℕ) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  apply le_antisymm
  · exact h1
  · exact h2

/-! ### R17. `Finset.inf'_le`, `le_trans` · context gains `minimum ≤ f i`; goal: `minimum ≤ b` → `f i ≤ b`
`Finset.mem_univ i` proves `i ∈ Finset.univ`: every element of a finite type is in `univ`. -/
example {ι : Type} [Fintype ι] (hS : (Finset.univ : Finset ι).Nonempty) (f : ι → ℕ) (i : ι) (b : ℕ)
    (h : f i ≤ b) : Finset.univ.inf' hS f ≤ b := by
  have h1 : Finset.univ.inf' hS f ≤ f i := Finset.inf'_le _ (Finset.mem_univ i)
  apply le_trans h1
  exact h

/-! ### R18. `by_contra hne` · context gains the negated goal; goal becomes `False` -/
example (q : Prop) (h : ¬q → False) : q := by
  by_contra hne
  exact h hne

/-! # Part W · Worked combinations -/

/-! ### W1. A fold with an arbitrary start value: R1, R2, R3, R6, R7, R10
The `cons` case is written without a bullet so that you can step through it. -/
def addTwice (acc n : ℕ) : ℕ := acc + 2 * n

theorem foldl_addTwice (xs : List ℕ) : ∀ acc, xs.foldl addTwice acc = acc + 2 * xs.sum := by
  induction xs with | nil => ?_ | cons n xs ih => ?_
  · intro acc
    rw [List.foldl_nil, List.sum_nil]
    omega
  intro acc
  rw [List.foldl_cons]
  rw [ih]
  unfold addTwice
  rw [List.sum_cons]
  omega

/-! ### W2. The same with the start value fixed to `0`: `ih` speaks about `0`, the goal about `addTwice 0 n`
`rw [ih]` fails here. The example finishes with W1 instead. -/
example (xs : List ℕ) : xs.foldl addTwice 0 = 2 * xs.sum := by
  induction xs with | nil => ?_ | cons n xs ih => ?_
  · rfl
  rw [List.foldl_cons]
  rw [foldl_addTwice]
  unfold addTwice
  rw [List.sum_cons]
  omega

/-! ### W3. Compare two counts: R13, R14, R15 -/
example (xs : List ℕ) : xs.count 7 ≤ xs.countP (fun n => n % 2 = 1) := by
  rw [List.count_eq_countP]
  apply List.countP_mono_left
  intro n hn h7
  rw [beq_iff_eq] at h7
  rw [decide_eq_true_eq]
  omega

/-! ### W4. A minimum is `b` if every value is at least `b` and one value is `b`: R16, R17, R7, R12 -/
def cheapest {n : ℕ} [NeZero n] (price : Fin n → ℕ) : ℕ := Finset.univ.inf' Finset.univ_nonempty price

example {n : ℕ} [NeZero n] (price : Fin n → ℕ) (b : ℕ) (k : Fin n) (hb : ∀ i, b ≤ price i)
    (hk : price k = b) : cheapest price = b := by
  apply le_antisymm
  · have h1 : cheapest price ≤ price k := Finset.inf'_le _ (Finset.mem_univ k)
    rw [hk] at h1
    exact h1
  · unfold cheapest
    apply Finset.le_inf'
    intro i _
    exact hb i

end M293Guide
