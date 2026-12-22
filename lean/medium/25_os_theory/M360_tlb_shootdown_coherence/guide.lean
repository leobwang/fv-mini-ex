/- Guide for M360 (TLB shootdown keeps every CPU coherent).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal". A hypothesis `k` in an entry is only there to finish the example;
it shows what the goal became.
The entries that need a machine use the guide's own toy, NOT the exercise's kernel: a score board.
`Play` is its step relation, `start` its first state, `Ok` its invariant.
Part W: worked combinations on the toy.
Assumed: Lean basics, in particular `structure`, `{ g with … }`, `inductive` and `Option`.
-/
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation

namespace M360Guide

/-- Toy state: the score of each player `p`, and the number of points played so far. -/
structure Game where
  score : Nat → Nat
  total : Nat

/-- Toy start: every score is 0. -/
def start : Game := ⟨fun _ => 0, 0⟩

/-- Toy steps. `point p`: player `p` wins a point. `join p k`: `p` (re)enters with a score `k` that is at
most `total`. -/
inductive Play (g : Game) : Game → Prop
  | point (p : Nat) :
      Play g { score := Function.update g.score p (g.score p + 1), total := g.total + 1 }
  | join (p k : Nat) (h : k ≤ g.total) :
      Play g { g with score := Function.update g.score p k }

/-- Toy invariant: nobody has more points than were played. -/
def Ok (g : Game) : Prop := ∀ p, g.score p ≤ g.total

/-- A pair of claims under one name. -/
def Both (A B : Prop) : Prop := A ∧ B

/-! # Part R · Reference entries -/

/-! ## One step -/

/-! ### R1. `obtain ⟨h₁, h₂⟩ := h` · context: `h : A ∧ B` → its two parts, also when `∧` is behind a name -/
example (A B G : Prop) (h : Both A B) (k : A → B → G) : G := by
  obtain ⟨h₁, h₂⟩ := h
  exact k h₁ h₂

/-! ### R2. `cases h with | …` · goal list: a step `h : Play g t` → one goal per constructor
`t` is replaced by the constructor's new state, and the guard becomes a hypothesis. Plain `cases h` does the
same and leaves the arguments without usable names (`p✝`); W1 shows the form with names. -/
example (g t : Game) (P : Game → Prop) (h : Play g t)
    (k₁ : ∀ p, P { score := Function.update g.score p (g.score p + 1), total := g.total + 1 })
    (k₂ : ∀ p n, n ≤ g.total → P { g with score := Function.update g.score p n }) : P t := by
  cases h
  · exact k₁ _
  · exact k₂ _ _ ‹_›

/-! ### R3. `constructor` · goal list: `A ∧ B` → `A`, `B`, also when `∧` is behind a name -/
example (A B : Prop) (k₁ : A) (k₂ : B) : Both A B := by
  constructor
  · exact k₁
  · exact k₂

/-! ### R4. `intro x` · goal and context: `∀ x, …` → `…` about a new `x`, also when `∀` is behind a name
Several names go in one `intro`; an assumption `A →` takes a name too. -/
example (g : Game) (k : ∀ p, g.score p ≤ g.total) : Ok g := by
  intro p
  exact k p

/-! ### R5. `simp only [Function.update_apply] at *` · goal and context: an updated function, applied → an `if`
It also reads the fields of a state literal: `{ score := a, total := b }.total` → `b`. -/
example (f : Nat → Nat) (a v x y : Nat) (P : Nat → Prop) (h : y = Function.update f a v x)
    (k : y = (if x = a then v else f x) → P (if x = a then v else f x)) :
    P (Function.update f a v x) := by
  simp only [Function.update_apply] at *
  exact k h

/-! An update inside an update, as for a table of tables: only the outer one becomes an `if`. The `if` is then a
function applied to `x`, and the inner update stays. That is expected; `grind` (R6) can go on from there. -/
example (f : Nat → Nat → Nat) (a b v x y : Nat) (P : Nat → Prop)
    (k : P ((if b = a then Function.update (f a) v y else f b) x)) :
    P (Function.update f a (Function.update (f a) v y) b x) := by
  simp only [Function.update_apply] at *
  exact k

/-! ### R6. `grind [D]` · closes a goal by splitting `if`s and using the hypotheses and the definition `D` -/
example (g : Game) (p q k : Nat) (h : Ok g) (hk : k ≤ g.total) :
    (if q = p then k else g.score q) ≤ g.total := by
  grind [Ok]

/-! ## All runs -/

/-! ### R7. `induction h with | refl | tail …` · goal list: a claim about the end of a run → start, and one more step
`Relation.ReflTransGen r a b`: zero or more `r`-steps lead from `a` to `b`. W2 shows the form with names. -/
example {α : Type} (r : α → α → Prop) (a b : α) (P : α → Prop) (h : Relation.ReflTransGen r a b)
    (k₁ : P a) (k₂ : ∀ x y, P x → r x y → P y) : P b := by
  induction h
  · exact k₁
  · exact k₂ _ _ ‹_› ‹_›

/-! ### R8. `simp [D] at h` · closes the goal when `h` becomes false, here `none = some n` -/
def nobody : Nat → Option Nat := fun _ => none
example (x n : Nat) (G : Prop) (h : nobody x = some n) : G := by
  simp [nobody] at h

/-! ## One run -/

/-! ### R9. `refine ⟨_, e, ?_⟩` · goal list: `∃ x, Q x ∧ R x` → the claim `R` about the witness
The type of `e : Q a` tells Lean the witness, so you need not write `a`. -/
example {α : Type} (Q R : α → Prop) (a : α) (e : Q a) (k : R a) : ∃ x, Q x ∧ R x := by
  refine ⟨_, e, ?_⟩
  exact k

/-! ### R10. `.head step run`, `.single step` · a run as one term; each `?_` in it becomes a goal
`Relation.ReflTransGen.head : r a b → Relation.ReflTransGen r b c → Relation.ReflTransGen r a c` and
`Relation.ReflTransGen.single : r a b → Relation.ReflTransGen r a b`. -/
example {α : Type} (r : α → α → Prop) (a b c : α) (k₁ : r a b) (k₂ : r b c) :
    Relation.ReflTransGen r a c := by
  refine .head (b := b) ?_ (.single ?_)
  · exact k₁
  · exact k₂

/-! The steps are constructors, and the guard is left as a goal. -/
example (g : Game) (p q : Nat) (k : 1 ≤ g.total + 1) : ∃ t, Relation.ReflTransGen Play g t := by
  refine ⟨_, .head (.point p) (.single (.join q 1 ?_))⟩
  exact k

/-! ### R11. `simp [h]` for `h : a ≠ b` · goal: a read at `a` skips an update at `b`
`h` settles the question `a = b`. If the goal asks `b = a`, use `h.symm`. -/
example (f : Nat → Nat) (a b v : Nat) (P : Nat → Prop) (h : a ≠ b) (k : P (f a)) :
    P (Function.update f b v a) := by
  simp [h]
  exact k
example (f : Nat → Nat) (a b v : Nat) (P : Nat → Prop) (h : a ≠ b) (k : P (f b)) :
    P (Function.update f a v b) := by
  simp [h.symm]
  exact k

/-! ### R12. `all_goals t` · runs `t` on every goal in the list -/
example (a b : Nat) (h : a = b) : b = a ∧ a + 1 = b + 1 := by
  constructor
  all_goals simp [h]

/-! # Part W · Worked combinations (the score board, not the exercise's kernel) -/

/-! ### W1. A step keeps the invariant: R2, R4, R5, R6 -/
theorem ok_play {g t : Game} (hg : Ok g) (h : Play g t) : Ok t := by
  cases h with
  | point p =>
    intro q
    simp only [Function.update_apply] at *
    grind [Ok]
  | join p k hk =>
    intro q
    simp only [Function.update_apply] at *
    grind [Ok]

/-! ### W2. So it holds after every run: R7, R4, then W1 -/
example (g : Game) (h : Relation.ReflTransGen Play start g) : Ok g := by
  induction h with
  | refl =>
    intro p
    simp [start]
  | tail _ hst ih => exact ok_play ih hst

/-! ### W3. A run for any two players `p ≠ q`: R9, R10, then R11 with R12 -/
example (p q : Nat) (h : p ≠ q) :
    ∃ g, Relation.ReflTransGen Play start g ∧ g.score p = 1 ∧ g.score q = 1 ∧ g.total = 1 := by
  refine ⟨_, .head (.point p) (.single (.join q 1 ?_)), ?_, ?_, ?_⟩
  all_goals simp [start, h]

end M360Guide
