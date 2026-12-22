/- Guide for M211 (Directory MSI keeps a single writer).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis named `g`, `g₁`, `g₂`, … in an entry is only there to finish the example.
The entries that need a state machine use the guide's own toy, NOT the exercise's protocol: a panel of
`n` lamps and a notepad with room for one lamp number. A lamp can go dead or dim, and its number is
then written down. The repairer reads only the note, never the lamps. `Event` is the toy's step
relation. As in the exercise, each step is a function on states with an `if` inside.
Part W: the exercise's three proof patterns on that toy.
Assumed: Lean basics up to E033, in particular `structure`, `inductive`, `induction` and `cases`.
-/
import Mathlib.Logic.Relation

namespace M211Guide

/-- Toy: the state of one lamp. -/
inductive Lamp
  | on
  | dim
  | dead
  deriving DecidableEq

/-- Toy state: `n` lamps, and the note (`none` when nothing is written down). -/
structure Panel (n : Nat) where
  lamp : Fin n → Lamp
  note : Option (Fin n)

/-- Toy start: every lamp is on, and there is no note. -/
def fresh (n : Nat) : Panel n := { lamp := fun _ => .on, note := none }

/-- Lamp `k` goes dead, and the note says `k`. -/
def burn {n : Nat} (k : Fin n) (p : Panel n) : Panel n where
  lamp j := if j = k then .dead else p.lamp j
  note := some k

/-- Lamp `k` goes dim, and the note says `k`. -/
def fade {n : Nat} (k : Fin n) (p : Panel n) : Panel n where
  lamp j := if j = k then .dim else p.lamp j
  note := some k

/-- The repairer replaces the lamp in the note, if there is a note, and clears the note. -/
def repair {n : Nat} (p : Panel n) : Panel n where
  lamp j := if p.note = some j then .on else p.lamp j
  note := none

/-- Toy steps. A lamp can go bad only while there is no note, because the notepad has one line. -/
inductive Event {n : Nat} (p : Panel n) : Panel n → Prop
  | burn (k : Fin n) (h : p.note = none) : Event p (burn k p)
  | fade (k : Fin n) (h : p.note = none) : Event p (fade k p)
  | repair : Event p (repair p)

/-- What we want to know in the toy: without a note, every lamp is on. -/
def Wanted {n : Nat} (p : Panel n) : Prop := p.note = none → ∀ j, p.lamp j = .on

/-- The toy's inductive invariant: every bad lamp is in the note. -/
def Sound {n : Nat} (p : Panel n) : Prop :=
  (∀ j, p.lamp j = .dead → p.note = some j) ∧
  (∀ j, p.lamp j = .dim → p.note = some j)

/-! # Part R · Reference entries -/

/-! ## A step that breaks a property -/

/-! ### R1. `refine ⟨w, _, ?_, .burn 1 ?_, ?_⟩` · goal list: the state, the step, and what is left to prove
`w` is written out. The `_` is the next state: Lean reads it off the step `burn 1`. -/
example (A B : Panel 2 → Prop) (g₁ : A { lamp := fun _ => .dim, note := none })
    (g₂ : B (burn 1 { lamp := fun _ => .dim, note := none })) :
    ∃ p p' : Panel 2, A p ∧ Event p p' ∧ B p' := by
  refine ⟨{ lamp := fun _ => .dim, note := none }, _, ?_, .burn 1 ?_, ?_⟩
  · exact g₁
  · rfl
  · exact g₂

/-! ### R2. `simp [D, f]` · closes a goal about a state that is written out
It unfolds the names, checks every index of `Fin 2`, and evaluates each `if`. -/
example : ¬ Wanted (repair { lamp := fun j => if j = 1 then .dead else .on, note := some 0 } : Panel 2) := by
  simp [Wanted, repair]

/-! ## One step keeps the invariant -/

/-! ### R3. `cases hstep` · goal list: one goal per constructor of the step relation
The next state `p'` is replaced by the state the step builds, and the guard enters the context. -/
example {n : Nat} (p p' : Panel n) (P : Panel n → Prop) (hstep : Event p p')
    (g₁ : ∀ k, p.note = none → P (burn k p)) (g₂ : ∀ k, p.note = none → P (fade k p))
    (g₃ : P (repair p)) : P p' := by
  cases hstep with
  | burn k h => ?_
  | fade k h => ?_
  | repair => ?_
  · exact g₁ k h
  · exact g₂ k h
  · exact g₃

/-! ### R4. `refine ⟨?_, ?_⟩` · goal list: a defined name for `A ∧ B` → one goal per conjunct
Write one `?_` per conjunct. No `unfold` is needed: `refine` looks through the name. -/
example {n : Nat} (p : Panel n) (g₁ : ∀ j, p.lamp j = .dead → p.note = some j)
    (g₂ : ∀ j, p.lamp j = .dim → p.note = some j) : Sound p := by
  refine ⟨?_, ?_⟩
  · exact g₁
  · exact g₂

/-! ### R5. `grind [D, f]` · closes a goal that follows from the hypotheses and the named definitions
It unfolds `D` and `f`, applies hypotheses that start with `∀`, splits each `if`, and knows that
`some a = some b` means `a = b` and that `some a` is not `none`. -/
example {n : Nat} (p : Panel n) (hinv : Sound p) :
    ∀ j, (repair p).lamp j = .dead → (repair p).note = some j := by
  grind [Sound, repair]

/-! ### R6. `dsimp only [f]` · goal: the fields of the state `f` builds are evaluated -/
example {n : Nat} (p : Panel n) (k j : Fin n) (P : Lamp → Prop)
    (g : P (if j = k then .dead else p.lamp j)) : P ((burn k p).lamp j) := by
  dsimp only [burn]
  exact g

/-! ### R7. `split` · goal list: `if c then a else b` in the goal → one goal with `c`, one with `¬c`
The new hypothesis has no usable name (`h✝`). `next h => …` after `·` gives it one. -/
example (c : Prop) [Decidable c] (a b : Lamp) (P : Lamp → Prop) (g₁ : c → P a) (g₂ : ¬c → P b) :
    P (if c then a else b) := by
  split
  · next h => exact g₁ h
  · next h => exact g₂ h

/-! ## Every reachable state -/

/-! ### R8. `induction hr with | refl => ?_ | tail _ hstep ih => ?_` · goal list: one goal per rule
`Relation.ReflTransGen r a b`: finitely many `r`-steps lead from `a` to `b`. Its two rules are `refl`
(zero steps) and `tail` (a run to `b✝`, then one step `r b✝ c✝`). `ih` is the goal for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (g₀ : P a)
    (g : ∀ x y, r x y → P x → P y) (hr : Relation.ReflTransGen r a b) : P b := by
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · exact g₀
  · exact g _ _ hstep ih

/-! ### R9. `simp [D, d₀]` · closes the invariant at the start: unfolds the invariant and the start state -/
example (n : Nat) : Sound (fresh n) := by
  simp [Sound, fresh]

/-! ### R10. `cases hj : f j` · goal list: one goal per value of `f j`, and `hj` records the value
`f j` in the goal is replaced by the value. The hypotheses keep `f j`; `hj` connects the two. -/
example {n : Nat} (f : Fin n → Lamp) (j : Fin n) (P : Lamp → Prop) (g₁ : f j = .on → P .on)
    (g₂ : f j = .dim → P .dim) (g₃ : f j = .dead → P .dead) : P (f j) := by
  cases hj : f j
  · exact g₁ hj
  · exact g₂ hj
  · exact g₃ hj

/-! # Part W · Worked combinations (on the lamp panel, not the exercise's protocol) -/

/-! ### W1. `Wanted` alone is not inductive: R1, then R2
The note says 0, but lamp 1 is dead. `Wanted` holds, because there is a note. After the repair of lamp 0
there is no note, and lamp 1 is still dead. No run reaches this state. -/
example : ∃ p p' : Panel 2, Wanted p ∧ Event p p' ∧ ¬ Wanted p' := by
  refine ⟨{ lamp := fun j => if j = 1 then .dead else .on, note := some 0 }, _, ?_, .repair, ?_⟩
  · simp [Wanted]
  · simp [Wanted, repair]

/-! ### W2. One goal of W3 by hand: `intro`, R6, R7, and the invariant where the lamp is an old one -/
example {n : Nat} (p : Panel n) (hinv : Sound p) (hn : p.note = none) (k : Fin n) :
    ∀ j, (burn k p).lamp j = .dead → (burn k p).note = some j := by
  obtain ⟨hdead, hdim⟩ := hinv
  intro j
  dsimp only [burn]
  split
  · next h =>
    intro _
    rw [h]
  · next h =>
    intro hj
    have hnote := hdead j hj
    rw [hn] at hnote
    contradiction

/-! ### W3. Every step keeps the stronger invariant: R3, R4, R5 -/
theorem sound_event {n : Nat} (p p' : Panel n) (hinv : Sound p) (hstep : Event p p') : Sound p' := by
  cases hstep <;> refine ⟨?_, ?_⟩ <;> grind [Sound, burn, fade, repair]

/-! ### W4. The wanted property in every reachable state: R8, R9 and W3 for `Sound`, then R10 and R5 -/
example {n : Nat} (p : Panel n) (hr : Relation.ReflTransGen Event (fresh n) p) : Wanted p := by
  have hsound : Sound p := by
    induction hr with
    | refl => simp [Sound, fresh]
    | tail _ hstep ih => exact sound_event _ _ ih hstep
  intro hn j
  cases hj : p.lamp j
  · rfl
  · grind [Sound]
  · grind [Sound]

end M211Guide
