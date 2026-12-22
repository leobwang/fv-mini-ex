/- Guide for M212 (Store buffering: forbidden under SC, allowed under TSO).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
A hypothesis named `g`, `g₀`, `g₁`, … in an entry is only there to finish the example; it shows what the
goal became.
The entries that need a machine use the guide's own toys, NOT the exercise's two threads:
  * a parcel that is filled and then stamped (`Parcel`, `empty`, `Work`), for the invariant;
  * a printer with a queue of jobs (`Printer`, `off`, `Act`), for the run with a buffer.
Part W: the exercise's proof patterns on those toys.
Assumed: Lean basics up to E033, in particular `structure`, `inductive`, `induction` and `cases`.
-/
import Mathlib.Logic.Relation

namespace M212Guide

/-- Toy state: how far the parcel is (`stage`), its weight, and the price on its stamp. -/
structure Parcel where
  stage : Nat
  weight : Nat
  price : Nat

/-- Toy start: nothing has been done yet. -/
def empty : Parcel := { stage := 0, weight := 0, price := 0 }

/-- Toy steps: put 3 kg in, then stamp the parcel with a price of 2 per kg. -/
inductive Work (p : Parcel) : Parcel → Prop
  | fill (h : p.stage = 0) : Work p { p with weight := 3, stage := 1 }
  | stamp (h : p.stage = 1) : Work p { p with price := 2 * p.weight, stage := 2 }

/-- Toy state: the jobs that wait (oldest first), the last page printed, the number on the display. -/
structure Printer where
  queue : List Nat
  page : Nat
  display : Nat

/-- Toy start: no jobs, nothing printed. -/
def off : Printer := { queue := [], page := 0, display := 0 }

/-- The newest job in the queue `q`; if there is none, `d`. -/
def newest (q : List Nat) (d : Nat) : Nat :=
  match q.reverse.head? with
  | some n => n
  | none => d

/-- Toy steps: job 7 enters the queue, the display is updated, or the oldest job is printed. -/
inductive Act (p : Printer) : Printer → Prop
  | submit (h : p.display = 0) : Act p { p with queue := p.queue ++ [7] }
  | refresh : Act p { p with display := newest p.queue p.page }
  | print (n : Nat) (rest : List Nat) (h : p.queue = n :: rest) :
      Act p { p with queue := rest, page := n }

/-! # Part R · Reference entries -/

/-! ## A fact about every reachable state -/

/-! ### R1. `induction hr with | refl => ?_ | tail _ hs ih => ?_` · goal list: one goal per rule
`Relation.ReflTransGen r a b`: zero or more `r`-steps lead from `a` to `b`. Its two rules are `refl`
(zero steps) and `tail` (a run to `b✝`, then one step `r b✝ c✝`). `ih` is the goal for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (g₀ : P a)
    (g : ∀ x y, r x y → P x → P y) (hr : Relation.ReflTransGen r a b) : P b := by
  induction hr with
  | refl => ?_
  | tail _ hs ih => ?_
  · exact g₀
  · exact g _ _ hs ih

/-! ### R2. `simp [d₀]` · closes the invariant at the start: `d₀` is the name of the start state -/
example : (empty.stage ≠ 0 → empty.weight = 3) ∧ (empty.stage = 2 → empty.price = 6) := by
  simp [empty]

/-! ### R3. `cases hs` · goal list: one goal per constructor of the step relation
The next state `p'` is replaced by the state the step builds, and the guard `h` enters the context. -/
example (p p' : Parcel) (P : Parcel → Prop) (hs : Work p p')
    (g₁ : p.stage = 0 → P { p with weight := 3, stage := 1 })
    (g₂ : p.stage = 1 → P { p with price := 2 * p.weight, stage := 2 }) : P p' := by
  cases hs with
  | fill h => ?_
  | stamp h => ?_
  · exact g₁ h
  · exact g₂ h

/-! ### R4. `simp_all` · closes a goal that follows by simplifying it with the hypotheses
It evaluates the fields of the new state, uses `h` inside `ih`, and `ih` in the goal. -/
example (p : Parcel) (h : p.stage = 1) (ih : p.stage ≠ 0 → p.weight = 3) :
    ({ p with price := 2 * p.weight, stage := 2 } : Parcel).price = 6 := by
  simp_all

/-! ### R5. `dsimp only` · goal: each field of a state that is written out is evaluated -/
example (p : Parcel) (P : Nat → Prop) (g : P p.weight) :
    P ({ p with price := 0, stage := 2 } : Parcel).weight := by
  dsimp only
  exact g

/-! ### R6. `refine ⟨fun _ => ?_, ?_⟩` · goal: `(A → B) ∧ C` → `B` and `C`
`fun _ =>` takes the premise `A` without giving it a name. -/
example (A B C : Prop) (g₁ : B) (g₂ : C) : (A → B) ∧ C := by
  refine ⟨fun _ => ?_, ?_⟩
  · exact g₁
  · exact g₂

/-! ### R7. `exact h.2.2` · closes a goal that is the last part of `h : A ∧ B ∧ C`
`∧` nests to the right: `h.1` proves `A`, `h.2.1` proves `B`, and `h.2.2` proves `C`. -/
example (A B C : Prop) (h : A ∧ B ∧ C) : C := by
  exact h.2.2

/-! ## A run that ends in a given state -/

/-! ### R8. `refine ⟨w, ?_, rfl, rfl⟩` · goal: `∃ p, R p ∧ …equations…` → `R w`
`w` is the witness. Each `rfl` proves one equation about it by computation; `?_` is what is left. -/
example (R : Printer → Prop) (g : R { queue := [], page := 4, display := 5 }) :
    ∃ p, R p ∧ p.queue = [] ∧ p.page = 4 := by
  refine ⟨{ queue := [], page := 4, display := 5 }, ?_, rfl, rfl⟩
  exact g

/-! ### R9. `refine .head h ?_` · goal: a run from `a` → a run from `b`, where `h : r a b` is a step
`.head` is short for
`Relation.ReflTransGen.head : r a b → Relation.ReflTransGen r b c → Relation.ReflTransGen r a c`. -/
example {α : Type} (r : α → α → Prop) (a b c : α) (h : r a b) (g : Relation.ReflTransGen r b c) :
    Relation.ReflTransGen r a c := by
  refine .head h ?_
  exact g

/-! ### R10. `refine .print n rest ?_` · goal: a step → the guard of the constructor you chose
The arguments say what is at the head of the queue and what is behind it. The guard is true by
computation, so `rfl` closes it. In one go: `.print 5 [6] rfl`. -/
example (d : Nat) : Act { queue := [5, 6], page := 0, display := d }
    { queue := [6], page := 5, display := d } := by
  refine .print 5 [6] ?_
  rfl

/-! ### R11. `simp [f]` · goal: the fields of a state are evaluated, with the definition `f` unfolded -/
example (R : Printer → Prop) (g : R { queue := [5, 6], page := 0, display := 6 }) :
    R { queue := [5] ++ [6], page := 0, display := newest [5, 6] 0 } := by
  simp [newest]
  exact g

/-! ### R12. `exact .refl` · closes a run from a state to itself (zero steps) -/
example {α : Type} (r : α → α → Prop) (a : α) : Relation.ReflTransGen r a a := by
  exact .refl

/-! # Part W · Worked combinations (the toys, not the exercise's threads) -/

/-! ### W1. A stamped parcel costs 6: true, but an induction on just that gets stuck
In the case `stamp`, `ih` says nothing about a parcel at stage 1. `simp_all` stops at
`2 * b✝.weight = 6`, so the fact that is missing is: at stage 1 the weight is 3. (`g` is only there to
finish the example; in a real proof you are stuck here.) -/
example (p : Parcel) (hr : Relation.ReflTransGen Work empty p)
    (g : ∀ q : Parcel, q.stage = 1 → 3 ≤ q.weight ∧ q.weight ≤ 3) : p.stage = 2 → p.price = 6 := by
  induction hr with
  | refl => simp [empty]
  | tail _ hs ih => ?_
  cases hs <;> simp_all
  rename_i h
  rw [Nat.le_antisymm (g _ h).2 (g _ h).1]

/-! ### W2. The case `stamp` with that fact added, by hand: R5, R6, then `ih` -/
example (p : Parcel) (h : p.stage = 1)
    (ih : (p.stage ≠ 0 → p.weight = 3) ∧ (p.stage = 2 → p.price = 6)) :
    (({ p with price := 2 * p.weight, stage := 2 } : Parcel).stage ≠ 0 →
      ({ p with price := 2 * p.weight, stage := 2 } : Parcel).weight = 3) ∧
    (({ p with price := 2 * p.weight, stage := 2 } : Parcel).stage = 2 →
      ({ p with price := 2 * p.weight, stage := 2 } : Parcel).price = 6) := by
  dsimp only
  have hw : p.weight = 3 := ih.1 (by simp [h])
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · exact hw
  · rw [hw]

/-! ### W3. The whole proof: the stronger statement first (R1, R2, R3, R4), then its last part (R7) -/
example (p : Parcel) (hr : Relation.ReflTransGen Work empty p) : p.stage = 2 → p.price = 6 := by
  have hinv : (p.stage ≠ 0 → p.weight = 3) ∧ (p.stage = 2 → p.price = 6) := by
    induction hr with
    | refl => simp [empty]
    | tail _ hs ih => cases hs <;> simp_all
  exact hinv.2

/-! ### W4. A run through the queue: R8, then R9 with R10 and R11 for each step, then R12
The display already shows 7 while the job still waits in the queue. -/
example : ∃ p, Relation.ReflTransGen Act off p ∧ p.queue = [] ∧ p.display = 7 := by
  refine ⟨{ queue := [], page := 7, display := 7 }, ?_, rfl, rfl⟩
  refine .head (.submit rfl) ?_
  simp [off]
  refine .head .refresh ?_
  simp [newest]
  refine .head (.print 7 [] rfl) ?_
  simp
  exact .refl

end M212Guide
