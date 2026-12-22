/- Guide for E134 (An SC interleaving witness).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
A hypothesis named `g` in an entry is only there to finish the example; it shows what the goal became.
The entries that need a machine use the guide's own toy, NOT the exercise's two threads: a lift with one
button, which calls it to floor 4. `Move` is its step relation and `idle` its start state.
Part W: a whole run of the toy.
Assumed: Lean basics up to E033, in particular `structure` and `inductive`.
-/
import Mathlib

namespace E134Guide

/-- Toy state: the floor the lift is on, and the floor it is called to (0 when nobody has called it). -/
structure Lift where
  floor : ℕ
  call : ℕ

/-- Toy start: on floor 1, not called. -/
def idle : Lift := { floor := 1, call := 0 }

/-- Toy steps: press the button, or ride to the floor the lift is called to. -/
inductive Move (l : Lift) : Lift → Prop
  | press (h : l.call = 0) : Move l { l with call := 4 }
  | ride (h : l.call = 4) : Move l { l with floor := l.call, call := 0 }

/-! # Part R · Reference entries -/

/-! ## The witness -/

/-! ### R1. `refine ⟨w, ?_, rfl, rfl⟩` · goal: `∃ l, R l ∧ …equations…` → `R w`
`w` is the witness. Each `rfl` proves one equation about it by computation; `?_` is what is left. -/
example (R : Lift → Prop) (g : R { floor := 2, call := 3 }) :
    ∃ l, R l ∧ l.floor = 2 ∧ l.call = 3 := by
  refine ⟨{ floor := 2, call := 3 }, ?_, rfl, rfl⟩
  exact g

/-! ## Building a run -/

/-! ### R2. `refine .head h ?_` · goal: a run from `a` → a run from `b`, where `h : r a b` is a step
`Relation.ReflTransGen r a c`: zero or more `r`-steps lead from `a` to `c`. `.head` is short for
`Relation.ReflTransGen.head : r a b → Relation.ReflTransGen r b c → Relation.ReflTransGen r a c`. -/
example {α : Type} (r : α → α → Prop) (a b c : α) (h : r a b) (g : Relation.ReflTransGen r b c) :
    Relation.ReflTransGen r a c := by
  refine .head h ?_
  exact g

/-! ### R3. `refine .press ?_` · goal: a step → the guard of the constructor you chose
Here the guard is true by computation, so `rfl` closes it. In one go: `.press rfl`. -/
example (n : ℕ) : Move { floor := n, call := 0 } { floor := n, call := 4 } := by
  refine .press ?_
  rfl

/-! ### R4. `dsimp only [d]` · goal: definition `d` unfolded, and each field of a state evaluated
After a step, the new state is written in terms of the old one. `dsimp only` computes its fields. -/
example (R : Lift → Prop) (g : R { floor := 1, call := 7 }) :
    R { floor := idle.floor, call := 7 } := by
  dsimp only [idle]
  exact g

/-! Once no defined name is left in the goal, plain `dsimp only` is enough. -/
example (R : Lift → Prop) (n : ℕ) (g : R { floor := n, call := 7 }) :
    R { floor := { floor := n, call := 0 : Lift }.floor, call := 7 } := by
  dsimp only
  exact g

/-! ### R5. `exact .refl` · closes a run from a state to itself (zero steps) -/
example {α : Type} (r : α → α → Prop) (a : α) : Relation.ReflTransGen r a a := by
  exact .refl

/-! # Part W · A worked combination (the lift, not the exercise's threads) -/

/-! ### W1. Some run takes the lift to floor 4: R1, then R2 with R3 and R4 for each step, then R5 -/
example : ∃ l, Relation.ReflTransGen Move idle l ∧ l.floor = 4 ∧ l.call = 0 := by
  refine ⟨{ floor := 4, call := 0 }, ?_, rfl, rfl⟩
  refine .head (.press rfl) ?_
  dsimp only [idle]
  refine .head (.ride rfl) ?_
  dsimp only
  exact .refl

end E134Guide
