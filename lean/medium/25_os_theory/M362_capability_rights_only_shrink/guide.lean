/- Guide for M362 (Capability derivation only shrinks rights).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` and `G` stand for "the rest of your goal". A hypothesis `k` in an entry is only there to finish the
example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a water tank, a relation on numbers).
Assumed: Lean basics.
-/
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation

namespace M362Guide

/-! ## The toy: a water tank
`level` is the water in the tank, `flow` what one tick of the clock adds. `Act t u` is one action that
takes the tank from state `t` to state `u`. -/

structure Tank where
  level : Nat
  flow : Nat

inductive Act (t : Tank) : Tank → Prop
  | tick : Act t { t with level := t.level + t.flow }
  | open2 (h : t.flow < 10) : Act t { t with flow := t.flow + 2 }

/-- The toy's invariant: both numbers are even. -/
def BothEven (t : Tank) : Prop := t.level % 2 = 0 ∧ t.flow % 2 = 0

/-! # Part R · Reference entries -/

/-! ## One step -/

/-! ### R1. `cases hs` for `hs : Act t u` · goal → one goal per constructor; `u` becomes the state it builds -/
example (t u : Tank) (P : Tank → Prop) (k1 : P { t with level := t.level + t.flow })
    (k2 : P { t with flow := t.flow + 2 }) (hs : Act t u) : P u := by
  cases hs
  · exact k1
  · exact k2

/-! ### R2. `grind [D]` · closes the goal: unfolds `D`, splits cases, instantiates `∀` facts
It also knows `Function.update`, `insert`, `erase`, `∩` and `⊆`. -/
example (t : Tank) (h : BothEven t) : BothEven { t with flow := t.flow + 2 } := by
  grind [BothEven]
example (A : Finset Nat) (f : Nat → Nat) (a v x : Nat) (h : ∀ y ∈ A, f y ≤ v) (hx : x ∈ insert a A) :
    Function.update f a v x ≤ v := by
  grind

/-! ## A whole run -/

/-! ### R3. `induction h with | refl => ?_ | tail _ hs ih => ?_` · goal → the start, and one more step
`Relation.ReflTransGen r a b`: zero or more `r`-steps lead from `a` to `b`. `ih` is the goal for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (k0 : P a)
    (k : ∀ x y, r x y → P x → P y) (h : Relation.ReflTransGen r a b) : P b := by
  induction h with
  | refl => ?_
  | tail _ hs ih => ?_
  · exact k0
  · exact k _ _ hs ih

/-! ### R4. `simp [D, start]` · closes a claim about a concrete state by computing with the definitions -/
def start : Tank where
  level := 0
  flow := 4
example : BothEven start := by
  simp [BothEven, start]

/-! ## A chain of links -/

/-! ### R5. `induction h with | single hr => ?_ | tail _ hr ih => ?_` · goal → one link, and one more link
`Relation.TransGen r a b`: one or more `r`-steps lead from `a` to `b`. `ih` is the goal for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (k1 : ∀ x, r a x → P x)
    (k : ∀ x y, r x y → P x → P y) (h : Relation.TransGen r a b) : P b := by
  induction h with
  | single hr => ?_
  | tail _ hr ih => ?_
  · exact k1 _ hr
  · exact k _ _ hr ih

/-! ### R6. `have h := hI x hx y hy` · context gains the `∀` fact `hI` for one `x` and one `y`
`_` in place of `x` or `y` lets Lean read it off from `hx` or `hy`: `hI _ hx _ hy`. -/
example (A : Finset Nat) (f : Nat → Option Nat) (Q : Nat → Nat → Prop) (G : Prop) (x y : Nat)
    (hI : ∀ i ∈ A, ∀ j, f i = some j → Q i j) (hx : x ∈ A) (hy : f x = some y) (k : Q x y → G) : G := by
  have h := hI x hx y hy
  exact k h

/-! ### R7. `obtain ⟨h₁, h₂, h₃⟩ := h` and `exact ⟨h₁, h₂, h₃⟩` · an `∧` in the context → its parts, and back -/
example (A B C G : Prop) (h : A ∧ B ∧ C) (k : A → B → C → G) : G := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact k h₁ h₂ h₃
example (A B C : Prop) (h₁ : A) (h₂ : B) (h₃ : C) : A ∧ B ∧ C := by
  exact ⟨h₁, h₂, h₃⟩

/-! ### R8. `h.trans h'` · joins `x = y` with `y = z`, and `A ⊆ B` with `B ⊆ C` -/
example (x y z : Nat) (G : Prop) (h : x = y) (h' : y = z) (k : x = z → G) : G := by
  have h'' := h.trans h'
  exact k h''
example (A B C : Finset Nat) (G : Prop) (h : A ⊆ B) (h' : B ⊆ C) (k : A ⊆ C → G) : G := by
  have h'' := h.trans h'
  exact k h''

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. "The level is always even" does not survive a tick by itself; `BothEven` does: R1, R2, R3, R4 -/
theorem act_even {t u : Tank} (hs : Act t u) (h : BothEven t) : BothEven u := by
  cases hs <;> grind [BothEven]

theorem run_even {t : Tank} (h : Relation.ReflTransGen Act start t) : BothEven t := by
  induction h with
  | refl => ?_
  | tail _ hs ih => ?_
  · simp [BothEven, start]
  · exact act_even hs ih

example (t : Tank) (h : Relation.ReflTransGen Act start t) : t.level % 2 = 0 := by
  have hI := run_even h
  exact hI.1

/-! ### W2. A fact about one link, lifted to a chain of any length: R5, R6, R8 -/
example (r : Nat → Nat → Prop) (f : Nat → Finset Nat) (hI : ∀ x y, r x y → f x ⊆ f y) (a b : Nat)
    (h : Relation.TransGen r a b) : f a ⊆ f b := by
  induction h with
  | single hr => ?_
  | tail _ hr ih => ?_
  · exact hI _ _ hr
  · have h' := hI _ _ hr
    exact ih.trans h'

end M362Guide
