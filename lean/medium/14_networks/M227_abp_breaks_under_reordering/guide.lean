/- Guide for M227 (The alternating-bit protocol fails over a reordering channel).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
A hypothesis named `g` in an entry is only there to finish the example; it shows what the goal became.
The entries that need a machine use the guide's own toy, NOT the exercise's protocol: a lift that keeps
a log of the floors where it stopped. `Move` is its step relation and `ground` its start state.
Part W: whole runs of the toy.
Assumed: Lean basics, in particular `structure`, `inductive`, `if … then … else` and lists.
-/
import Mathlib

namespace M227Guide

/-- Toy state: the lift's current floor, and the log of the floors where it stopped. -/
structure Lift where
  floor : ℕ
  log : List ℕ

/-- Toy start: floor 0, empty log. -/
def ground : Lift := ⟨0, []⟩

/-- Toy steps. `stop`: log the current floor `k`. `climb`: take any entry `k` out of the log, and go up
one floor if `k` is the current floor. -/
inductive Move (e : Lift) : Lift → Prop
  | stop (k : ℕ) (h : e.floor = k) : Move e { e with log := k :: e.log }
  | climb (k : ℕ) (h : k ∈ e.log) :
      Move e { e with
        floor := if k = e.floor then e.floor + 1 else e.floor
        log := e.log.erase k }

/-! # Part R · Reference entries -/

/-! ## The witness and the claims about it -/

/-! ### R1. `refine ⟨a, ?_, ?_⟩` · goal: `∃ x, Q x ∧ R x` → one goal per claim, about the witness `a` -/
example {α : Type} (Q R : α → Prop) (a : α) (hq : Q a) (hr : R a) : ∃ x, Q x ∧ R x := by
  refine ⟨a, ?_, ?_⟩
  · exact hq
  · exact hr

/-! ### R2. `decide` · closes a statement that Lean can evaluate: no variables, only concrete values
It reads the field of a state literal by itself. -/
example : ¬ (⟨3, [2, 0]⟩ : Lift).log <+: [2, 1, 0] := by
  decide

example : 0 ∈ (⟨3, [2, 0]⟩ : Lift).log := by
  decide

/-! ## Building a run from its start -/

/-! ### R3. `refine .head h ?_` · goal: a run from `a` → a run from `b`, where `h : r a b` is a step
`Relation.ReflTransGen r a c`: zero or more `r`-steps lead from `a` to `c`. `.head` is short for
`Relation.ReflTransGen.head : r a b → Relation.ReflTransGen r b c → Relation.ReflTransGen r a c`. -/
example {α : Type} (r : α → α → Prop) (a b c : α) (h : r a b) (g : Relation.ReflTransGen r b c) :
    Relation.ReflTransGen r a c := by
  refine .head h ?_
  exact g

/-! ### R4. `refine .climb 1 ?_` · goal: a step → the guard of the constructor you chose
The first argument is the data of the step. Lean evaluates `if` and `erase` to check the new state. -/
example : Move ⟨1, [1, 0]⟩ ⟨2, [0]⟩ := by
  refine .climb 1 ?_
  decide

/-! ### R5. `rfl` · closes an equation whose two sides evaluate to the same value, here a list lookup -/
example : [5, 7][(⟨1, []⟩ : Lift).floor]? = some 7 := by
  rfl

/-! ### R6. `refine .single ?_` · goal: a run → one step
`Relation.ReflTransGen.single : r a b → Relation.ReflTransGen r a b`.
If no step is left, because the run goes from a state to itself, `exact .refl` closes the goal. -/
example {α : Type} (r : α → α → Prop) (a b : α) (g : r a b) : Relation.ReflTransGen r a b := by
  refine .single ?_
  exact g

example {α : Type} (r : α → α → Prop) (a : α) : Relation.ReflTransGen r a a := by
  exact .refl

/-! ## Reading the state you are in -/

/-! ### R7. `simp [D]` · goal: state literals are evaluated (`if`, `erase`, `!`, fields, definition `D`)
`l.erase x` drops the first copy of `x` only. An `if` with concrete values picks its branch.
If the state is already a plain literal, there is nothing to evaluate, and `simp` fails. -/
example (c : Lift) (g : Relation.ReflTransGen Move ⟨0, [0]⟩ c) :
    Relation.ReflTransGen Move { floor := ground.floor, log := 0 :: ground.log } c := by
  simp [ground]
  exact g

example (P : Lift → Prop) (g : P ⟨3, [1, 2]⟩) :
    P { floor := if 2 = 2 then 2 + 1 else 2, log := [2, 1, 2].erase 2 } := by
  simp
  exact g

/-! ### R8. `refine .head (b := b) h ?_` · the same as R3, and you write the new state yourself
`(b := …)` sets the argument of `Relation.ReflTransGen.head` called `b`: the state after the step.
Do not write `simp` after it: the state is already a literal. -/
example (c : Lift) (g : Relation.ReflTransGen Move ⟨0, [0]⟩ c) : Relation.ReflTransGen Move ground c := by
  refine .head (b := ⟨0, [0]⟩) (.stop 0 rfl) ?_
  exact g

/-! # Part W · Worked combinations (the lift, not the exercise's protocol) -/

/-! ### W1. A run whose states Lean computes: R3 with R4, then R7, per action; R6 at the end
You can delete the `simp` lines afterwards. They only make the goal readable. -/
example : Relation.ReflTransGen Move ground ⟨1, [1]⟩ := by
  refine .head (.stop 0 rfl) ?_
  simp [ground]
  refine .head (.climb 0 (by decide)) ?_
  simp
  exact .single (.stop 1 rfl)

/-! ### W2. "Some run reaches a state with …": R1, then a run whose states you write (R8), then R2 -/
example : ∃ e, Relation.ReflTransGen Move ground e ∧ e.log.length < e.floor := by
  refine ⟨⟨1, []⟩, ?_, ?_⟩
  · refine .head (b := ⟨0, [0]⟩) (.stop 0 rfl) ?_
    exact .single (.climb 0 (by decide))
  · decide

/-! ### W3. W1 without `simp`: the goal keeps every update unevaluated, and grows with every action -/
example : Relation.ReflTransGen Move ground ⟨1, [1]⟩ := by
  refine .head (.stop 0 rfl) ?_
  refine .head (.climb 0 (by decide)) ?_
  exact .single (.stop 1 rfl)

end M227Guide
