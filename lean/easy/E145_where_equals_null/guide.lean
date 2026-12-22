/- Guide for E145 (WHERE x = NULL returns nothing).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on `relay` (defined below) and on numbers, not on the exercise's `eq3`.
Assumed: Lean basics.
-/
import Mathlib

namespace E145Guide

/-- The three states of a lamp. `deriving DecidableEq` lets Lean compute whether two states are equal. -/
inductive Lamp | on | off | broken
  deriving DecidableEq

/-- A relay with an optional delay passes the lamp's state on, with or without the delay. -/
def relay : Option ℕ → Lamp → Lamp
  | none, l => l
  | some _, l => l

/-! # Part R · Reference entries -/

/-! ## A function defined by cases on an `Option` -/

/-! ### R1. `cases o` (`o : Option α`) · goal list: a `none` goal and a `some` goal
In the `some` goal the context gains the value inside, printed `val✝` (you cannot type that name). -/
example {α : Type} (P : Option α → Prop) (h0 : P none) (h1 : ∀ a, P (some a)) (o : Option α) :
    P o := by
  cases o
  exact h0
  exact h1 _

/-! ### R2. `rfl` · closes an equation whose sides compute to the same thing
`relay` picks its line from the constructor `some`, so its left side computes to `l`. -/
example (n : ℕ) (l : Lamp) : relay (some n) l = l := by
  rfl

/-! ## An empty filter -/

/-! ### R3. `List.filter_eq_nil_iff` · `l.filter p = [] ↔ ∀ a ∈ l, ¬p a = true` · goal: `… = []` → a `∀`
The test `p` returns a `Bool`. If it is written as a proposition (`f x = c`), Lean wraps it in
`decide (…)`, the `Bool` that is `true` exactly when the proposition holds. -/
example {α : Type} (l : List α) (p : α → Bool) (h : ∀ a ∈ l, ¬p a = true) : l.filter p = [] := by
  rw [List.filter_eq_nil_iff]
  exact h

/-! ### R4. `intro x hx` · goal `∀ a ∈ l, Q a` → context gains `x` and `hx : x ∈ l`, goal `Q x` -/
example {α : Type} (l : List α) (Q : α → Prop) (h : ∀ a, Q a) : ∀ a ∈ l, Q a := by
  intro x hx
  exact h x

/-! ### R5. `rw [hf]` with `hf : ∀ y, f y = c` · goal: `f x` → `c`, also inside `decide (…)`
`hf` can be a theorem you have already proved. `rw` finds the argument `x` by itself. -/
example {α γ : Type} [DecidableEq γ] (f : α → γ) (c d : γ) (hf : ∀ y, f y = c) (x : α)
    (h : ¬decide (c = d) = true) : ¬decide (f x = d) = true := by
  rw [hf]
  exact h

/-! ### R6. `decide` · closes a decidable goal that contains no variables, by evaluating it -/
example : ¬decide (Lamp.broken = Lamp.on) = true := by
  decide

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. R1, then R2 in each goal. In one line: `cases o <;> rfl` -/
example (o : Option ℕ) (l : Lamp) : relay o l = l := by
  cases o
  rfl
  rfl

/-! ### W2. R3, R4, R5 (with the library's `Nat.mul_zero : n * 0 = 0`), R6 -/
example (l : List ℕ) : l.filter (fun n => n * 0 = 1) = [] := by
  rw [List.filter_eq_nil_iff]
  intro n hn
  rw [Nat.mul_zero]
  decide

end E145Guide
