/- Guide for M327 (All-gather: every node must receive n−1 blocks).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a running sum, a 6-node counter
table, a cast of a ℕ bound).
Assumed: Lean basics.
-/
import Mathlib

namespace M327Guide

/-! # Part R · Reference entries -/

/-! ## One message: unfolding and splitting -/

/-! ### R1. `unfold d` / `unfold d at h` · goal (or hypothesis `h`): the name `d` → its body -/
def twice (f : ℕ → ℕ) (x : ℕ) : ℕ := f (f x)

example (f : ℕ → ℕ) (x : ℕ) (P : ℕ → Prop) (h : P (f (f x))) : P (twice f x) := by
  unfold twice
  exact h

example (f : ℕ → ℕ) (x y : ℕ) (P : ℕ → Prop) (hy : twice f x = y) (h : f (f x) = y → P y) :
    P y := by
  unfold twice at hy
  exact h hy

/-! ### R2. `split_ifs with h₁ h₂` · goal list: every `if` in the goal → two goals; context gains
the guard (`h₁ : Q`) or its negation (`h₁ : ¬Q`). Two `if`s give four goals. The names after `with`
are used in the order the new hypotheses appear, so the second guard is named once per branch:
`with hq hr hr`. -/
example (Q R : Prop) [Decidable Q] [Decidable R] (a b c d : ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ x y, P x y) : P (if Q then a else b) (if R then c else d) := by
  split_ifs with hq hr hr
  all_goals exact h _ _

/-! ### R3. `Function.update_self` · `Function.update f a b a = b` · goal: the updated entry,
read at the updated point, is the new value -/
example {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) (P : β → Prop) (h : P b) :
    P (Function.update f a b a) := by
  rw [Function.update_self]
  exact h

/-! ### R4. `Function.update_of_ne` · `a ≠ a' → Function.update f a' b a = f a` · goal: read at
another point, the update changes nothing. It takes the proof of `a ≠ a'` as its argument; a
hypothesis `hd : ¬a' = a` has the sides the other way round, and `Ne.symm hd : a ≠ a'` turns it. -/
example {α β : Type} [DecidableEq α] (f : α → β) (a a' : α) (b : β) (hd : ¬a' = a) (P : β → Prop)
    (h : P (f a)) : P (Function.update f a' b a) := by
  rw [Function.update_of_ne (Ne.symm hd)]
  exact h

/-! ### R5. `Finset.card_insert_le` · `#(insert a s) ≤ #s + 1` · closes the goal with `exact`
`#s` is `s.card`, the number of elements of the finite set `s`; inserting one element adds at most
one (none if `a ∈ s` already). -/
example {α : Type} [DecidableEq α] (a : α) (s : Finset α) : (insert a s).card ≤ s.card + 1 := by
  exact Finset.card_insert_le a s

/-! ### R6. `omega` · closes a goal of linear arithmetic over ℕ or ℤ, using the hypotheses
It knows that ℕ subtraction stops at 0 (`a - 1` is `0` when `a = 0`). It treats every other
expression, `#s` or a list length, as an unknown number. -/
example (a b c : ℕ) (h1 : a ≤ b + c) (h2 : b ≤ 1) : a - 1 ≤ c := by
  omega

/-! ## A whole trace: induction on the list -/

/-! ### R7. `induction l generalizing a with` · goal list: one goal per list shape; with
`generalizing a`, the hypothesis `ih` holds for EVERY `a`, not only the one in the goal.
Arms `?_` leave both cases as goals, so the infoview shows them. -/
example {α : Type} (P : List α → ℕ → Prop) (hnil : ∀ a, P [] a)
    (hcons : ∀ x l, (∀ a, P l a) → ∀ a, P (x :: l) a) (l : List α) (a : ℕ) : P l a := by
  induction l generalizing a with | nil => ?_ | cons x l ih => ?_
  · exact hnil a
  · exact hcons x l ih a

/-- The same induction without `generalizing`: `ih : P l a` is about the fixed `a` only. -/
example {α : Type} (P : List α → ℕ → Prop) (h : ∀ l a, P l a) (l : List α) (a : ℕ) : P l a := by
  induction l with | nil => ?_ | cons x l ih => ?_
  · exact h [] a
  · exact h (x :: l) a

/-! ### R8. `List.foldl_cons` · `(x :: l).foldl f b = l.foldl f (f b x)` · goal: the first element
is applied to the start value, and the rest of the list runs from there -/
example {α β : Type} (f : β → α → β) (b : β) (x : α) (l : List α) (P : β → Prop)
    (h : P (l.foldl f (f b x))) : P ((x :: l).foldl f b) := by
  rw [List.foldl_cons]
  exact h

/-! ### R9. `List.filter_cons` · goal: filtering `x :: l` → an `if` on whether `x` passes -/
example {α : Type} (p : α → Bool) (x : α) (l : List α) (P : List α → Prop)
    (h : P (if p x = true then x :: l.filter p else l.filter p)) : P ((x :: l).filter p) := by
  rw [List.filter_cons]
  exact h

/-! ### R10. `by_cases hd : Q` · goal list: one goal → two; context gains `hd : Q` in the first
and `hd : ¬Q` in the second -/
example (Q G : Prop) (h1 : Q → G) (h2 : ¬Q → G) : G := by
  by_cases hd : Q
  · exact h1 hd
  · exact h2 hd

/-! ### R11. `simp [hd] at h ⊢` · hypothesis `h` and goal: `simp` with the fact `hd` decides the
`if`s in both. A filter's guard is `decide (c = v) = true`; with `hd : c = v`, `simp` makes it true.
`⊢` in the `at` list means the goal. -/
example {α : Type} [DecidableEq α] (c v : α) (hd : c = v) (A B : List α) (a b n : ℕ)
    (h : n ≤ if c = v then a else b) : n ≤ (if decide (c = v) = true then A else B).length + a := by
  simp [hd] at h ⊢
  omega

/-! ## The end state: counting a whole set -/

/-! ### R12. `Finset.card_fin` · `#(univ : Finset (Fin n)) = n` · goal or hypothesis: the size of
the set of all labels `0, …, n - 1` -/
example (n : ℕ) (P : ℕ → Prop) (h : P n) : P (Finset.univ : Finset (Fin n)).card := by
  rw [Finset.card_fin]
  exact h

/-! ### R13. `Finset.card_singleton` · `#{a} = 1` · goal or hypothesis -/
example {α : Type} (a : α) (P : ℕ → Prop) (h : P 1) : P ({a} : Finset α).card := by
  rw [Finset.card_singleton]
  exact h

/-! ## From a count to bytes: casts into ℚ -/

/-! ### R14. `exact_mod_cast h` · closes a goal that is `h` with casts `(↑a : ℚ)` added
`(a : ℚ)` is the natural number `a` read as a rational, printed `↑a`. -/
example (a b : ℕ) (h : a ≤ b + 1) : (a : ℚ) ≤ b + 1 := by
  exact_mod_cast h

/-! ### R15. `apply mul_le_mul_of_nonneg_right` · `b ≤ c → 0 ≤ a → b * a ≤ c * a` · goal list:
the product inequality → its two premises -/
example (b c a : ℚ) (h1 : b ≤ c) (h2 : 0 ≤ a) : b * a ≤ c * a := by
  apply mul_le_mul_of_nonneg_right
  · exact h1
  · exact h2

/-! ### R16. `linarith` · closes a linear inequality over ℚ or ℝ from the hypotheses -/
example (x y : ℚ) (h : x ≤ y + 1) : x - 1 ≤ y := by
  linarith

/-! ### R17. `positivity` · closes `0 ≤ e` or `0 < e` by the shape of `e`; for a variable it
looks for a hypothesis `0 ≤ x` -/
example (M : ℚ) (k : ℕ) (hM : 0 ≤ M) : 0 ≤ M / k := by
  positivity

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A running sum: the start value changes at every step, so generalize it (R7, R8)
Without `generalizing a`, `ih` speaks about the start value `a`, but after R8 the goal runs from
`a + x`, and `ih` does not apply. -/
example (l : List ℕ) (a : ℕ) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with | nil => simp | cons x l ih => ?_
  rw [List.foldl_cons]
  rw [ih (a + x)]
  rw [List.sum_cons]
  omega

/-! ### W2. A 6-node counter table: one bump raises an entry by at most 1 (R10, R3, R4, R6) -/
def bumpAt (f : Fin 6 → ℕ) (d : Fin 6) : Fin 6 → ℕ := Function.update f d (f d + 1)

example (f : Fin 6 → ℕ) (d v : Fin 6) : bumpAt f d v ≤ f v + 1 := by
  unfold bumpAt
  by_cases hd : d = v
  · rw [← hd, Function.update_self]
  · rw [Function.update_of_ne (Ne.symm hd)]
    omega

/-! ### W3. A ℕ bound with subtraction, moved into ℚ: drop the `-` first (R6, R14, R16)
`((a - 2 : ℕ) : ℚ)` is not `(a : ℚ) - 2` when `a < 2`, so state the ℕ fact without `-`. -/
example (a b : ℕ) (h : a - 2 ≤ b) : (a : ℚ) - 2 ≤ b := by
  have h1 : a ≤ b + 2 := by omega
  have h2 : (a : ℚ) ≤ b + 2 := by exact_mod_cast h1
  linarith

end M327Guide
