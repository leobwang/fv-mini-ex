/- Guide for M367 (Acquiring locks in order prevents circular wait).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal". A hypothesis `k` in an entry is only there to finish the
example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (heights, coins, rock-paper-scissors).
Assumed: Lean basics.
-/
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Relation

namespace M367Guide

/-! # Part R · Reference entries -/

/-! ## Chains -/

/-! ### R1. `induction h with | single hr => … | tail _ hr ih => …` · goal → two goals: one link; one more link
`TransGen r a b` is a chain of one or more links `r`. `?_` leaves a goal open. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (h : Relation.TransGen r a b)
    (k1 : ∀ b, r a b → P b) (k2 : ∀ b c, P b → r b c → P c) : P b := by
  induction h with | single hr => ?_ | tail _ hr ih => ?_
  · exact k1 _ hr
  · exact k2 _ _ ih hr

/-! ## Using and proving statements hidden behind a definition -/

/-- `x` and `y` have a common number in their sets. -/
def Common {α : Type} (A : α → Finset ℕ) (x y : α) : Prop := ∃ n, n ∈ A x ∧ n ∈ A y

/-- Every value that `f` returns is below `b`. -/
def Below {α : Type} (f : α → Option ℕ) (b : ℕ) : Prop := ∀ x n, f x = some n → n < b

/-! ### R2. `obtain ⟨n, hx, hy⟩ := h` · context: `h : ∃ n, … ∧ …` → the number `n` and its facts
It looks through a definition such as `Common` by itself. -/
example {α : Type} (A : α → Finset ℕ) (x y : α) (G : Prop) (h : Common A x y)
    (k : ∀ n, n ∈ A x → n ∈ A y → G) : G := by
  obtain ⟨n, hx, hy⟩ := h
  exact k n hx hy

/-! ### R3. `have h := hb _ _ hx` · context gains the conclusion of a `∀ … → …` fact
`hb : Below f b` is used like a function. `_` is an argument that Lean reads off a later one. -/
example {α : Type} (f : α → Option ℕ) (b : ℕ) (x : α) (n : ℕ) (G : Prop) (hb : Below f b)
    (hx : f x = some n) (k : n < b → G) : G := by
  have h := hb _ _ hx
  exact k h

/-! ### R4. `refine ⟨n, hn, ?_⟩`, then `intro` · goal: `∃ n, … ∧ …` → what is left to show about `n` -/
example {α : Type} (f : α → Option ℕ) (x : α) (n : ℕ) (Q : ℕ → Prop) (hn : f x = some n)
    (k : ∀ m, Q m → n < m) : ∃ i, f x = some i ∧ ∀ m, Q m → i < m := by
  refine ⟨n, hn, ?_⟩
  intro m hm
  exact k m hm

/-! ## Order -/

/-! ### R5. `h.trans h'` · joins `a < b` and `b < c` to `a < c` -/
example (a b c : ℕ) (G : Prop) (h : a < b) (h' : b < c) (k : a < c → G) : G := by
  have h'' := h.trans h'
  exact k h''

/-! ### R6. `exact lt_irrefl a h` · closes the goal `False` when `h : a < a` -/
example (a : ℕ) (h : a < a) : False := by
  exact lt_irrefl a h

/-! ## Concrete tables and chains -/

inductive Coin
  | penny | dime

/-- Which coin has label `n`. -/
def coin : ℕ → Option Coin
  | 0 => some .penny
  | 1 => some .dime
  | _ => none

def worth : Coin → ℕ
  | .penny => 1
  | .dime => 10

/-! ### R7. `rcases n with _ | _ | n`, `cases c` · goal → one goal per case: `0`, `1`, `n + 2`; one per constructor -/
example (P : ℕ → Prop) (n : ℕ) (k0 : P 0) (k1 : P 1) (k2 : ∀ n, P (n + 2)) : P n := by
  rcases n with _ | _ | n
  · exact k0
  · exact k1
  · exact k2 n
example (P : Coin → Prop) (c : Coin) (k1 : P .penny) (k2 : P .dime) : P c := by
  cases c
  · exact k1
  · exact k2

/-! ### R8. `simp_all [D]` · closes a case: computes with the table `D` in goal and hypotheses
In the first example the table says `dime`, so `h` is false. In the second the goal is `1 < 10`. -/
example (h : coin 1 = some .penny) : 1 < worth .penny := by
  simp_all [coin]
example : 1 < worth .dime := by
  simp_all [worth]

/-! ### R9. `refine .head (b := m) hm ?_`, `exact .single h` · goal: a chain from `a` → the rest of it, from `m`
`.head` and `.single` are short for `Relation.TransGen.head` and `Relation.TransGen.single`. -/
example {α : Type} (r : α → α → Prop) (a m c : α) (hm : r a m) (h : r m c) : Relation.TransGen r a c := by
  refine .head (b := m) hm ?_
  exact .single h

inductive Hand
  | rock | scissors | paper

def num : Hand → ℕ
  | .rock => 0
  | .scissors => 1
  | .paper => 2

/-- `x` beats `y`: rock (0) beats scissors (1), scissors beats paper (2), paper beats rock. -/
def Beats (x y : Hand) : Prop := ∃ n, num x = n ∧ num y = (n + 1) % 3

/-! ### R10. `exact ⟨n, rfl, rfl⟩` · closes a concrete `∃ n, … = … ∧ … = …`: you give `n`, `rfl` computes -/
example : Beats .paper .rock := by
  exact ⟨2, rfl, rfl⟩

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. No cycle, because a number grows along every link: R1, R5, then R6
The theorem speaks of a chain from `a` to `a`; the induction is on a chain from `a` to any `b`. -/
theorem height_lt {α : Type} {r : α → α → Prop} {height : α → ℕ} (hr : ∀ x y, r x y → height x < height y)
    {a b : α} (h : Relation.TransGen r a b) : height a < height b := by
  induction h with
  | single h1 => exact hr _ _ h1
  | tail _ h1 ih => exact ih.trans (hr _ _ h1)

example {α : Type} (r : α → α → Prop) (height : α → ℕ) (hr : ∀ x y, r x y → height x < height y) (a : α) :
    ¬ Relation.TransGen r a a := by
  intro h
  exact lt_irrefl _ (height_lt hr h)

/-! ### W2. A fact about every entry of a table: R7 twice, then R8 on every goal with `<;>` -/
example : ∀ n c, coin n = some c → n < worth c := by
  intro n c h
  rcases n with _ | _ | n <;> cases c <;> simp_all [coin, worth]

/-! ### W3. A concrete cycle of three links: R9 with R10 -/
example : Relation.TransGen Beats .rock .rock := by
  refine .head (b := .scissors) ⟨0, rfl, rfl⟩ ?_
  refine .head (b := .paper) ⟨1, rfl, rfl⟩ ?_
  exact .single ⟨2, rfl, rfl⟩

end M367Guide
