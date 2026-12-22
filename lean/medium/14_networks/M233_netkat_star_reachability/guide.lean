/- Guide for M233 (Multi-hop forwarding with NetKAT star).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (numbers, a counter language).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace M233Guide

/-! # The toy: programs on one counter -/

/-- `both p q` runs `p` and `q` separately from the same start. -/
inductive Prog where
  | stay
  | add (k : ℕ)
  | both (p q : Prog)

/-- The set of values the counter can end with, from the start value `n`. -/
def ends : Prog → ℕ → Set ℕ
  | .stay, n => {n}
  | .add k, n => {n + k}
  | .both p q, n => ends p n ∪ ends q n

/-- The values one move can lead to: from 4 to 7, from 7 to 9, from nowhere else. -/
def move (n : ℕ) : Set ℕ := (if n = 4 then {n + 3} else ∅) ∪ (if n = 7 then {n + 2} else ∅)

/-! # Part R · Reference entries -/

/-! ## A big union inside a set -/

/-! ### R1. `simp only [D]`, `D` defined by cases · goal: `D` of a known constructor → that case's body
`ends p` stays as it is, because `p` is a variable. -/
example (p : Prog) (k n : ℕ) (P : Set ℕ → Prop) (h : P ({n + k} ∪ ends p n)) :
    P (ends (.both (.add k) p) n) := by
  simp only [ends]
  exact h

/-! ### R2. `apply Set.iUnion_subset` · goal: a union over all `i` inside `t` → every `s i` inside `t` -/
example {α : Type} (s : ℕ → Set α) (t : Set α) (h : ∀ i, s i ⊆ t) : ⋃ i, s i ⊆ t := by
  apply Set.iUnion_subset
  exact h

/-! ### R3. `induction n with` · goal → two goals: `n = 0`, and `n + 1` with the hypothesis `ih` for `n`
In the exercise put each proof after its `=>`, indented on the next lines (W1). Here `?_` leaves the
goal open, so that the infoview shows both goals together. -/
example (P : ℕ → Prop) (h0 : P 0) (h1 : ∀ n, P n → P (n + 1)) (n : ℕ) : P n := by
  induction n with
  | zero => ?_
  | succ n ih => ?_
  · exact h0
  · exact h1 n ih

/-! ### R4. `Function.iterate_zero_apply` · goal: `f` applied 0 times to `a` → `a` -/
example {α : Type} (f : α → α) (a : α) (P : α → Prop) (h : P a) : P (f^[0] a) := by
  rw [Function.iterate_zero_apply]
  exact h

/-! ### R5. `Set.singleton_subset_iff` · goal: `{a} ⊆ t` → `a ∈ t` -/
example {α : Type} (a : α) (t : Set α) (h : a ∈ t) : {a} ⊆ t := by
  rw [Set.singleton_subset_iff]
  exact h

/-! ### R6. `Function.iterate_succ_apply'` · goal: `n + 1` applications → the last one, outside `n`
Mind the prime. Without it the FIRST application is split off: `f^[n] (f a)`. -/
example {α : Type} (f : α → α) (n : ℕ) (a : α) (P : α → Prop) (h : P (f (f^[n] a))) :
    P (f^[n + 1] a) := by
  rw [Function.iterate_succ_apply']
  exact h

/-! ### R7. `apply Set.iUnion₂_subset` · goal: a union over the MEMBERS of `s` inside `t` → one member each -/
example {α β : Type} (s : Set α) (u : α → Set β) (t : Set β) (h : ∀ x ∈ s, u x ⊆ t) :
    ⋃ x ∈ s, u x ⊆ t := by
  apply Set.iUnion₂_subset
  exact h

/-! ### R8. `hst hx` · `hst : s ⊆ t` is a function: from `hx : a ∈ s` it makes a proof of `a ∈ t` -/
example {α : Type} (s t : Set α) (a : α) (hst : s ⊆ t) (hx : a ∈ s) (Q : α → Prop)
    (h : ∀ x ∈ t, Q x) : Q a := by
  have ht : a ∈ t := hst hx
  exact h a ht

/-! ## One element of a big union -/

/-! ### R9. `simp only [Set.mem_iUnion]` · goal: `a` in the union over all `i` → there is an `i` -/
example {α : Type} (s : ℕ → Set α) (a : α) (h : ∃ i, a ∈ s i) : a ∈ ⋃ i, s i := by
  simp only [Set.mem_iUnion]
  exact h

/-! ### R10. `refine ⟨3, ?_⟩` · goal: `∃ i, Q i` → `Q 3` -/
example (Q : ℕ → Prop) (h : Q 3) : ∃ i, Q i := by
  refine ⟨3, ?_⟩
  exact h

/-! ### R11. `simp [D] at hy` · context: membership in a set built from `if`, `∪`, `{…}` → `=`, `∧`, `∨`
In a goal write `simp [D, h]`; there `h` decides the `if`s (W2). -/
example (n y : ℕ) (hy : y ∈ move n) (G : Prop)
    (h : n = 4 ∧ y = n + 3 ∨ n = 7 ∧ y = n + 2 → G) : G := by
  simp [move] at hy
  exact h hy

/-! ## Sets given by a property -/

/-! ### R12. `T ⊆ {x | A x}` · the same claim as `∀ x ∈ T, A x`; Lean accepts one for the other -/
example {α : Type} (T : Set α) (A : α → Prop) (h : ∀ x ∈ T, x ∈ {x | A x}) : ∀ x ∈ T, A x := by
  have hsub : T ⊆ {x | A x} := h
  exact hsub

/-! ### R13. `refine ⟨?_, ?_⟩` · goal: `a ∈ {x | A x ∧ B x}` → `A a` and `B a`
With both proofs at hand write `exact ⟨ha, hb⟩`. `rfl` proves a part such as `f a = f a`. -/
example {α : Type} (A B : α → Prop) (a : α) (ha : A a) (hb : B a) : a ∈ {x | A x ∧ B x} := by
  refine ⟨?_, ?_⟩
  · exact ha
  · exact hb

/-! ### R14. `rintro x ⟨hA, hB⟩ y hy` · goal loses `∀ x ∈ …` and `⊆`; context gains `x`, `y` and facts
`s ⊆ t` means `∀ y, y ∈ s → y ∈ t`, so `y hy` introduces an element of `s`. -/
example {α : Type} (A B : α → Prop) (u : α → Set α) (t : Set α)
    (h : ∀ x, A x → B x → ∀ y ∈ u x, y ∈ t) : ∀ x ∈ {x | A x ∧ B x}, u x ⊆ t := by
  rintro x ⟨hA, hB⟩ y hy
  exact h x hA hB y hy

/-! ### R15. `rcases hy with ⟨hc, rfl⟩ | ⟨hd, rfl⟩` · goal → one goal per side of `∨`
`rfl` in the place of `y = a` uses the equation to remove one variable. Here both sides are variables,
and Lean keeps the name `y`: it replaces `a` (then `b`) by `y`. If the right side is not a variable, it
is `y` that is replaced and leaves the context (W4). -/
example {α : Type} (C D : Prop) (a b y : α) (P : α → Prop) (hy : C ∧ y = a ∨ D ∧ y = b)
    (h1 : C → P a) (h2 : D → P b) : P y := by
  rcases hy with ⟨hc, rfl⟩ | ⟨hd, rfl⟩
  · exact h1 hc
  · exact h2 hd

/-! ## Reading and writing fields -/

/-! ### R16. `Function.update_of_ne hc` · goal: read ANOTHER place → the old value
`Function.update g a b` is the function `g`, except that its value at `a` is `b`.
`hc : c ≠ a`: the place read comes first, the place written second. -/
example {α β : Type} [DecidableEq α] (g : α → β) (a c : α) (b : β) (hc : c ≠ a) (P : β → Prop)
    (h : P (g c)) : P (Function.update g a b c) := by
  rw [Function.update_of_ne hc]
  exact h

/-! ### R17. `Function.update_self` · goal: read the place just written → the value written -/
example {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) (P : β → Prop) (h : P b) :
    P (Function.update g a b a) := by
  rw [Function.update_self]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Induction on the number of applications: R3, R4, R6
A function `f` on points: if `f` never leaves `S`, then neither do `n` applications of `f`. -/
theorem walk_mem {α : Type} (f : α → α) (a : α) (S : Set α) (h0 : a ∈ S) (hS : ∀ x ∈ S, f x ∈ S)
    (n : ℕ) : f^[n] a ∈ S := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply]
    exact h0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hS (f^[n] a) ih

/-! ### W2. One element of a big union: R9, R10, then `simp` computes (R11)
With `h : m = 4` the moves are 4 → 7 → 9, so 2 moves reach `m + 5`. -/
example (m : ℕ) (h : m = 4) : m + 5 ∈ ⋃ n, (fun T => ⋃ x ∈ T, move x)^[n] {m} := by
  simp only [Set.mem_iUnion]
  refine ⟨2, ?_⟩
  simp [move, h]

/-! ### W3. Use a lemma about "never leaves `S`" by giving it the set of good elements: R13, R14
`apply` reads the set off the goal and leaves the two hypotheses of `walk_mem`. -/
example (n : ℕ) : (fun k => k + 2)^[n] 4 ∈ {k | 4 ≤ k ∧ k % 2 = 0} := by
  apply walk_mem
  · exact ⟨le_rfl, rfl⟩
  · rintro k ⟨h4, h2⟩
    refine ⟨?_, ?_⟩
    · exact Nat.le_add_right_of_le h4
    · rw [Nat.add_mod_right]
      exact h2

/-! ### W4. A record with one place overwritten: R15, then R16 and R17
The first case writes place 0, the second writes place 1. Reading the place that was written needs R17,
reading the other place needs R16. Four goals in a row: place 1, place 0, for each case. -/
example (g k : Fin 2 → ℕ) (h1 : g 1 = 8)
    (hk : g 0 = 3 ∧ k = Function.update g 0 6 ∨ g 0 = 5 ∧ k = Function.update g 1 8) :
    k 1 = 8 ∧ k 0 ≤ 6 := by
  rcases hk with ⟨h3, rfl⟩ | ⟨h5, rfl⟩
  all_goals constructor
  rw [Function.update_of_ne (by decide)]
  exact h1
  rw [Function.update_self]
  rw [Function.update_self]
  rw [Function.update_of_ne (by decide)]
  omega

end M233Guide
