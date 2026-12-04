/- Guide for M333 (Credit-based flow control never overflows the receiver buffer).
Part R: one reference entry per tactic or term the exercise needs, stated with typed placeholders.
Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries that need a concrete relation use a toy: two jars of water, `Pour` moves one unit.
Part W: worked combinations on that toy (NOT the exercise's link).
Assumed: Lean basics.
-/
import Mathlib

namespace M333Guide

/-- Toy state: units of water in jar `a` and in jar `b`. -/
structure Jar where
  a : ℕ
  b : ℕ

/-- Toy relation: pour one unit from a non-empty jar into the other. -/
inductive Pour : Jar → Jar → Prop
  | ab (j : Jar) (h : 0 < j.a) : Pour j { j with a := j.a - 1, b := j.b + 1 }
  | ba (j : Jar) (h : 0 < j.b) : Pour j { j with a := j.a + 1, b := j.b - 1 }

/-! # Part R · Reference entries -/

/-! ## A counterexample to "this bound is preserved" -/

/-! ### R1. `intro h` on `¬ P` · goal `¬ P` → `False`; context gains `h : P`
`¬ P` is `P → False`, so `intro` works on it as on any implication. -/
example (P : Prop) (h0 : P → False) : ¬ P := by
  intro h
  exact h0 h

/-! ### R2. `simp only` · goal: a field of a structure literal is evaluated
`⟨2, 0⟩ : Jar` is the literal `{ a := 2, b := 0 }`. The update `{ j with a := j.a - 1 }` is the literal
that copies the other fields from `j`, and Lean prints it as `{ a := j.a - 1, b := j.b }`. `simp only`
with no lemmas reduces `{ a := x, b := y }.a` to `x`. -/
example (j : Jar) (P : ℕ → Prop) (h : P (j.a - 1)) : P ({ j with a := j.a - 1 }).a := by
  simp only
  exact h

/-! ### R3. A constructor is a proof: `Pour.ab _ (by decide)` · closes `Pour j j'`
The constructor's type fixes the next state; Lean accepts any `j'` that computes to it. The `_` is the
jar, read off the goal; `(by decide)` proves `0 < j.a` for a literal `j`. -/
example : Pour ⟨2, 0⟩ ⟨1, 1⟩ := by
  exact Pour.ab _ (by decide)

/-! ### R4. `have h1 := h a _ hq hs` · context gains the instance of a `∀` hypothesis
Arguments go in order. A `_` is filled in from the types of the later arguments: here `b` from `hs`. -/
example {α : Type} (Q R : α → Prop) (S : α → α → Prop) (h : ∀ x y, Q x → S x y → R y)
    (a b : α) (hq : Q a) (hs : S a b) : R b := by
  have h1 := h a _ hq hs
  exact h1

/-! ### R5. `simp at h1` · closes the goal when `h1` simplifies to `False`
`simp` evaluates the fields of the literals and the numeral comparison `2 ≤ 1`. -/
example (P : Prop) (h1 : ({ a := 2, b := 0 } : Jar).a ≤ 1) : P := by
  simp at h1

/-! ## Induction over a run -/

/-! ### R6. `induction h with | refl => ?_ | tail _ hstep ih => ?_` · goal list: one goal per rule
`Relation.ReflTransGen r a b`: `b` is reached from `a` by finitely many `r`-steps. Its two rules:
`refl` (zero steps) and `tail` (a run to `b✝`, then one step `r b✝ c✝`). In `tail`, `ih` is the goal for
`b✝`, and the new goal is for `c✝`. The `_` names the run itself, which is not needed. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (h : Relation.ReflTransGen r a b)
    (h0 : P a) (hs : ∀ x y, r x y → P x → P y) : P b := by
  induction h with
  | refl => ?_
  | tail _ hstep ih => ?_
  · exact h0
  · exact hs _ _ hstep ih

/-! ### R7. `unfold D at h ⊢` · goal and context: the definition `D` → its body, in `h` and the goal -/
def Full (j : Jar) : Prop := j.a + j.b = 3

example (j j' : Jar) (h : Full j) (h' : j.a + j.b = 3 → j'.a + j'.b = 3) : Full j' := by
  unfold Full at h ⊢
  exact h' h

/-! ### R8. `cases hstep` · goal list: one goal per constructor of the relation
The next state is replaced by what the constructor builds, and the constructor's hypothesis enters
the context (as `h✝`, or under the name given in `cases hstep with | ab h => ?_ | ba h => ?_`). -/
example (j j' : Jar) (P : Jar → Prop) (hab : ∀ k : Jar, 0 < k.a → P { k with a := k.a - 1, b := k.b + 1 })
    (hba : ∀ k : Jar, 0 < k.b → P { k with a := k.a + 1, b := k.b - 1 }) (hstep : Pour j j') : P j' := by
  cases hstep with
  | ab h => ?_
  | ba h => ?_
  · exact hab j h
  · exact hba j h

/-! ### R9. `omega` · closes linear arithmetic over ℕ, with the truncated `-` of ℕ
`x - 1` is truncated (0 - 1 = 0); the hypothesis `0 < x` lets `omega` treat it as exact. -/
example (x y : ℕ) (h : 0 < x) : x - 1 + (y + 1) = x + y := by
  omega

/-! ## Some move is enabled -/

/-! ### R10. `by_cases hp : p` · goal list: two goals, with `hp : p` and with `hp : ¬p` -/
example (p G : Prop) (h1 : p → G) (h2 : ¬ p → G) : G := by
  by_cases hp : p
  · exact h1 hp
  · exact h2 hp

/-! ### R11. `exact ⟨_, proof⟩` · closes `∃ x, Q x`; the witness `_` is read off the proof's type -/
example (j : Jar) (h : 0 < j.a) : ∃ j', Pour j j' := by
  exact ⟨_, Pour.ab j h⟩

/-! ### R12. `omega` on any goal · closes it when the arithmetic hypotheses contradict each other
When the goal is not arithmetic (`G` here, `∃ …` in the exercise), `omega` tries to prove `False`. -/
example (G : Prop) (x : ℕ) (h1 : x = 2) (h2 : ¬ 0 < x) : G := by
  omega

/-! # Part W · Worked combinations (on the jars, not the exercise's link) -/

/-! ### W1. "Jar `a` holds at most 1" is not preserved: R1, R4 with R3, R5
From `⟨1, 1⟩`, pouring b → a gives `⟨2, 0⟩`. -/
example : ¬ ∀ j j' : Jar, j.a ≤ 1 → Pour j j' → j'.a ≤ 1 := by
  intro h
  have h1 := h ⟨1, 1⟩ _ (by decide) (Pour.ba _ (by decide))
  simp at h1

/-! ### W2. Pouring keeps the total: R6, rfl, R7, R8, R2, R9 -/
theorem full_of_run (j : Jar) (h : Relation.ReflTransGen Pour ⟨3, 0⟩ j) : Full j := by
  induction h with
  | refl => ?_
  | tail _ hstep ih => ?_
  · rfl
  unfold Full at ih ⊢
  cases hstep
  all_goals simp only
  all_goals omega

/-! ### W3. A reachable pair of jars can always pour: W2, R7, R10, R11, R12 -/
example (j : Jar) (h : Relation.ReflTransGen Pour ⟨3, 0⟩ j) : ∃ j', Pour j j' := by
  have hf := full_of_run j h
  unfold Full at hf
  by_cases ha : 0 < j.a
  · exact ⟨_, Pour.ab j ha⟩
  by_cases hb : 0 < j.b
  · exact ⟨_, Pour.ba j hb⟩
  omega

end M333Guide
