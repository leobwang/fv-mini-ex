/- Guide for E141 (NetKAT: a write followed by its own test).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a counter language, plain sets).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E141Guide

/-! # Part R · Reference entries -/

/-! ### R1. `funext x` · context gains `x`; goal: two equal functions → equal values at `x` -/
example {α β : Type} (g k : α → β) (h : ∀ x, g x = k x) : g = k := by
  funext x
  exact h x

/-- Programs on one counter. `both p q` runs `p` and `q` separately from the same start. -/
inductive Prog where
  | stay
  | add (k : ℕ)
  | both (p q : Prog)

/-- The set of values the counter can end with, from the start value `n`. -/
def ends : Prog → ℕ → Set ℕ
  | .stay, n => {n}
  | .add k, n => {n + k}
  | .both p q, n => ends p n ∪ ends q n

/-! ### R2. `simp only [D]`, `D` defined by cases · goal: `D` of a known constructor → that case's body
It repeats: the smaller programs inside `both` are evaluated too. -/
example (k n : ℕ) (P : Set ℕ → Prop) (h : P ({n + k} ∪ {n})) :
    P (ends (.both (.add k) .stay) n) := by
  simp only [ends]
  exact h

/-! ### R3. `Set.biUnion_singleton` · goal: a union over the one-element set `{a}` → its only member -/
example {α β : Type} (a : α) (s : α → Set β) (P : Set β → Prop) (h : P (s a)) :
    P (⋃ x ∈ ({a} : Set α), s x) := by
  rw [Set.biUnion_singleton]
  exact h

/-! ### R4. `Function.update_self` · goal: read the place just written → the value written
`Function.update g a b` is the function `g`, except that its value at `a` is `b`. -/
example {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) (P : β → Prop) (h : P b) :
    P (Function.update g a b a) := by
  rw [Function.update_self]
  exact h

/-! ### R5. `if_pos hc` · goal: an `if` whose condition is proved by `hc` → its `then` branch
For a condition `b = b` the proof is `rfl`: `rw [if_pos rfl]`. -/
example {α : Type} (c : Prop) [Decidable c] (hc : c) (s t : α) (P : α → Prop) (h : P s) :
    P (if c then s else t) := by
  rw [if_pos hc]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two functions that return sets: R1, R2, then a set fact -/
example (p : Prog) : ends (.both p p) = ends p := by
  funext n
  simp only [ends]
  rw [Set.union_self]

/-! ### W2. A one-element union around an `if`: R3 puts `3` in for `x`, then R5
`rw` closes the last goal by itself, because both sides are then the same. -/
example : (⋃ x ∈ ({3} : Set ℕ), if x = 3 then {x + 1} else ∅) = ({3 + 1} : Set ℕ) := by
  rw [Set.biUnion_singleton]
  rw [if_pos rfl]

end E141Guide
