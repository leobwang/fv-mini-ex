/- Guide for M221 (Two-phase commit is atomic).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis named `g` in an entry is only there to finish the example.
The entries that need a protocol use the guide's own toy, NOT the exercise's commit protocol: a depot
with four parcels and a notice board. When parcel `i` arrives, the note `i` goes on the board. The
clerk never looks at the parcels: he closes the depot after he sees note 0. `Work` is the toy's step
relation and `CanReach` its reachable states. The board is a `Finset`, a finite set. It only grows, like
a set of sent messages.
Part W: finding an invariant, and the whole proof pattern, on that toy.
Assumed: Lean basics up to E033, in particular `structure`, `inductive`, `induction` and `cases`.
-/
import Mathlib

namespace M221Guide

/-- Toy state: which of the four parcels are here, whether the depot is closed, the notes on the board. -/
structure Depot where
  here : Fin 4 → Bool
  closed : Bool
  board : Finset (Fin 4)

/-- Toy start: no parcel, open, empty board. -/
def Morning (d : Depot) : Prop := (∀ i, d.here i = false) ∧ d.closed = false ∧ d.board = ∅

/-- Toy steps: parcel `i` arrives and its note is put up, or the clerk sees note 0 and closes. -/
inductive Work (d : Depot) : Depot → Prop
  | arrive (i : Fin 4) (h : d.here i = false) :
      Work d { d with here := Function.update d.here i true, board := insert i d.board }
  | close (h : 0 ∈ d.board) : Work d { d with closed := true }

/-- A run of zero or more steps leads from a start state to `d`. -/
def CanReach (d : Depot) : Prop := ∃ d₀, Morning d₀ ∧ Relation.ReflTransGen Work d₀ d

/-- What we want to know in the toy: a closed depot has parcel 0. -/
def Wanted (d : Depot) : Prop := d.closed = true → d.here 0 = true

/-- The toy's inductive invariant: `Wanted`, and every note on the board is true. -/
def Sound (d : Depot) : Prop :=
  (d.closed = true → d.here 0 = true) ∧ (∀ i, i ∈ d.board → d.here i = true)

/-- Something has happened: the depot is closed, or there is a note. -/
def Busy (d : Depot) : Prop := d.closed = true ∨ ∃ i, i ∈ d.board

/-! # Part R · Reference entries -/

/-! ## The induction over a run -/

/-! ### R1. `obtain ⟨x, ha, hb⟩ := h` · context: `h : ∃ x, A x ∧ B x` → `x`, `ha : A x`, `hb : B x` -/
example {α : Type} (A B : α → Prop) (G : Prop) (h : ∃ x, A x ∧ B x) (g : ∀ x, A x → B x → G) : G := by
  obtain ⟨x, ha, hb⟩ := h
  exact g x ha hb

/-! `obtain` also looks through a definition: `Morning d` is a name for an `∧` of three facts. -/
example (d : Depot) (G : Prop) (h : Morning d)
    (g : (∀ i, d.here i = false) → d.closed = false → d.board = ∅ → G) : G := by
  obtain ⟨hp, hc, hb⟩ := h
  exact g hp hc hb

/-! ### R2. `induction hr with | refl => ?_ | tail _ hstep ih => ?_` · goal list: one goal per rule
`Relation.ReflTransGen r a b`: finitely many `r`-steps lead from `a` to `b`. Its two rules are `refl`
(zero steps) and `tail` (a run to `b✝`, then one step `r b✝ c✝`). `ih` is the goal for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (g₀ : P a)
    (g : ∀ x y, r x y → P x → P y) (hr : Relation.ReflTransGen r a b) : P b := by
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · exact g₀
  · exact g _ _ hstep ih

/-! ### R3. `simp [D, h₁, h₂, …]` · closes the start state: unfolds `D`, then uses every fact about it
`i ∈ ∅` is false and `false = true` is false, so both implications in `Sound` hold. -/
example (d : Depot) (hp : ∀ i, d.here i = false) (hc : d.closed = false) (hb : d.board = ∅) :
    Sound d := by
  simp [Sound, hp, hc, hb]

/-! ## One step of the protocol -/

/-! ### R4. `cases hstep` · goal list: one goal per step of the protocol
The next state `d'` is replaced by the state the step builds, and the guard enters the context. The
fields that `{ d with … }` does not name are copied, as in `board := d.board`. -/
example (d d' : Depot) (P : Depot → Prop) (hstep : Work d d')
    (g₁ : ∀ i, d.here i = false →
      P { here := Function.update d.here i true, closed := d.closed, board := insert i d.board })
    (g₂ : 0 ∈ d.board → P { here := d.here, closed := true, board := d.board }) : P d' := by
  cases hstep with
  | arrive i h => ?_
  | close h => ?_
  · exact g₁ i h
  · exact g₂ h

/-! ### R5. `grind [D]` · closes a goal: unfolds `D` everywhere, then splits cases and uses equalities
It takes conjunctions apart, applies the hypotheses that start with `∀`, and knows what
`Function.update f k v` and `insert a S` mean. -/
example (d : Depot) (k : Fin 4) (ih : Sound d) :
    Sound { here := Function.update d.here k true, closed := d.closed, board := insert k d.board } := by
  grind [Sound]

/-! ## When a step fails: find the conjunct and read the goal -/

/-! ### R6. `refine ⟨?_, ?_⟩` · goal: a defined name for `A ∧ B` → one goal per conjunct
Write one `?_` per conjunct. No `unfold` is needed: `refine` looks through the name. -/
example (d : Depot) (g₁ : d.closed = true → d.here 0 = true) (g₂ : ∀ i, i ∈ d.board → d.here i = true) :
    Sound d := by
  refine ⟨?_, ?_⟩
  · exact g₁
  · exact g₂

/-! ### R7. `t <;> try u` · goal list: runs `u` on every goal of `t`, and keeps the goals where `u` fails
`try u` never fails. Without `try`, one goal where `u` fails is an error for the whole line. -/
example (A B : Prop) (ha : A) (g : A → B) : A ∧ B := by
  refine ⟨?_, ?_⟩ <;> try exact ha
  exact g ha

/-! ### R8. `simp only [Function.update_apply, Finset.mem_insert]` · goal: what the new state holds
`Function.update f k v i` becomes `if i = k then v else f i`, and `i ∈ insert k S` becomes
`i = k ∨ i ∈ S`. `simp only` also reads a field off a state: `{ …, closed := c, … }.closed` is `c`. -/
example (f : Fin 4 → Bool) (S : Finset (Fin 4)) (c : Bool) (k i : Fin 4)
    (g : (i = k ∨ i ∈ S) → (if i = k then true else f i) = true) :
    i ∈ ({ here := Function.update f k true, closed := c, board := insert k S } : Depot).board →
      ({ here := Function.update f k true, closed := c, board := insert k S } : Depot).here i = true := by
  simp only [Function.update_apply, Finset.mem_insert]
  exact g

/-! ## Using the invariant -/

/-! ### R9. `rcases h with hc | ⟨x, hx⟩` · goal list: `h : A ∨ ∃ x, B x` → one goal for each side
It also looks through a definition, such as `Busy d` in W3. -/
example {α : Type} (A : Prop) (B : α → Prop) (G : Prop) (h : A ∨ ∃ x, B x) (g₁ : A → G)
    (g₂ : ∀ x, B x → G) : G := by
  rcases h with hc | ⟨x, hx⟩
  · exact g₁ hc
  · exact g₂ x hx

/-! ### R10. `cases v` · goal list: a Boolean `v` → one goal with `false` for `v`, one with `true`
Needed when a hypothesis speaks only of `some true` or only of `some false`. -/
example (P : Bool → Prop) (v : Bool) (g₁ : P false) (g₂ : P true) : P v := by
  cases v
  · exact g₁
  · exact g₂

/-! Here `grind` alone fails: `h` says `some v`, and it does not try the two values of `v` by itself. -/
example (o : Option Bool) (v : Bool) (A : Prop) (h : o = some v) (ht : o = some true → A)
    (hf : o = some false → A) : A := by
  cases v <;> grind

/-! With `cases Bool` in the brackets, `grind` splits every Boolean itself, also one without a name. -/
example (o : Option Bool) (v : Bool) (A : Prop) (h : o = some v) (ht : o = some true → A)
    (hf : o = some false → A) : A := by
  grind [cases Bool]

/-! # Part W · Worked combinations (on the parcel depot, not the exercise's protocol) -/

/-! ### W1. Why `Wanted` alone is not inductive: the step `close` gets stuck
The clerk saw a note, but `ih : Wanted d` says nothing about notes. The goal that is left asks for the
missing fact: a note on the board is true. Here `g` supplies it. A real proof must put it into the
invariant, as `Sound` does. -/
example (d d' : Depot) (hstep : Work d d') (ih : Wanted d) (g : 0 ∈ d.board → d.here 0 = true) :
    Wanted d' := by
  cases hstep with
  | arrive i h => grind [Wanted]
  | close h => ?_
  intro _
  simp only
  exact g h

/-! ### W2. The stronger invariant holds in every reachable state: R1, R2, then R1, R3 and R4, R5 -/
theorem sound_of_canReach (d : Depot) (hd : CanReach d) : Sound d := by
  obtain ⟨d₀, h₀, hr⟩ := hd
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · obtain ⟨hp, hc, hb⟩ := h₀
    simp [Sound, hp, hc, hb]
  cases hstep <;> grind [Sound]

/-! ### W3. A consequence, with no second induction: W2, then R9 and R5 -/
example (d : Depot) (hd : CanReach d) (h : Busy d) : ∃ i, d.here i = true := by
  have hsound := sound_of_canReach d hd
  rcases h with hc | ⟨i, hi⟩
  · grind [Sound]
  · grind [Sound]

end M221Guide
