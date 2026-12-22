/- Guide for E139 (A run through a lossy channel).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
A hypothesis named `g` in an entry is only there to finish the example; it shows what the goal became.
The entries that need a machine use the guide's own toy, NOT the exercise's channel: a coin jar with a
lid. `Act` is its step relation and `new` its start state.
Part W: whole runs of the toy.
Assumed: Lean basics up to E033, in particular `structure` and `inductive`.
-/
import Mathlib

namespace E139Guide

/-- Toy state: the number of coins in the jar, and whether its lid is shut. -/
structure Jar where
  coins : ℕ
  shut : Bool

/-- Toy start: an empty jar, shut. -/
def new : Jar := { coins := 0, shut := true }

/-- Toy steps: unlock the lid (always possible), or add `k` coins (only when the lid is not shut). -/
inductive Act (j : Jar) : Jar → Prop
  | unlock : Act j { j with shut := false }
  | add (k : ℕ) (h : j.shut = false) : Act j { j with coins := j.coins + k }

/-! # Part R · Reference entries -/

/-! ## Building a run from its start -/

/-! ### R1. `refine .head h ?_` · goal: a run from `a` → a run from `b`, where `h : r a b` is a step
`Relation.ReflTransGen r a c`: zero or more `r`-steps lead from `a` to `c`. `.head` is short for
`Relation.ReflTransGen.head : r a b → Relation.ReflTransGen r b c → Relation.ReflTransGen r a c`. -/
example {α : Type} (r : α → α → Prop) (a b c : α) (h : r a b) (g : Relation.ReflTransGen r b c) :
    Relation.ReflTransGen r a c := by
  refine .head h ?_
  exact g

/-! ### R2. `refine .single ?_` · goal: a run → one step
`Relation.ReflTransGen.single : r a b → Relation.ReflTransGen r a b`. -/
example {α : Type} (r : α → α → Prop) (a b : α) (g : r a b) : Relation.ReflTransGen r a b := by
  refine .single ?_
  exact g

/-! ## Proving one step -/

/-! ### R3. `exact .unlock` · closes a step whose constructor has no arguments -/
example (n : ℕ) : Act { coins := n, shut := true } { coins := n, shut := false } := by
  exact .unlock

/-! ### R4. `refine .add 3 ?_` · goal: a step → the guard of the constructor you chose
The first argument is the data of the step, here 3 coins. The guard is true by computation, so `rfl`
closes it. In one go: `exact .add 3 rfl`. -/
example (n : ℕ) : Act { coins := n, shut := false } { coins := n + 3, shut := false } := by
  refine .add 3 ?_
  rfl

/-! ## Extending a run at its end -/

/-! ### R5. `have h' := h.tail hs` · context gains a run that is one step longer
`h.tail hs` is short for `Relation.ReflTransGen.tail h hs`, where
`Relation.ReflTransGen.tail : Relation.ReflTransGen r a b → r b c → Relation.ReflTransGen r a c`. -/
example {α : Type} (r : α → α → Prop) (a b c : α) (h : Relation.ReflTransGen r a b) (hs : r b c) :
    Relation.ReflTransGen r a c := by
  have h' := h.tail hs
  exact h'

/-! # Part W · Worked combinations (the jar, not the exercise's channel) -/

/-! ### W1. A run written from its start: R1 with R3, R1 with R4, then R2 and R4 -/
example : Relation.ReflTransGen Act new { coins := 7, shut := false } := by
  refine .head .unlock ?_
  refine .head (.add 5 rfl) ?_
  refine .single ?_
  exact .add 2 rfl

/-! ### W2. A run that is given, made longer at its end: R5 with R4, twice -/
example (n : ℕ) (h : Relation.ReflTransGen Act new { coins := n, shut := false }) :
    Relation.ReflTransGen Act new { coins := n + 5 + 2, shut := false } := by
  have h1 := h.tail (.add 5 rfl)
  exact h1.tail (.add 2 rfl)

end E139Guide
