/- Guide for E138 (A lock server: an inductive invariant over reachable states).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis named `g` in an entry is only there to finish the example.
The entries that need a protocol use the guide's own toy, NOT the exercise's lock server: four water
tanks and one shared limit. `Pump` is its step relation, `CanReach` its reachable states, and `Safe`
its invariant (no tank is above the limit).
Part W: the whole proof pattern on that toy.
Assumed: Lean basics up to E033, in particular `structure`, `inductive`, `induction` and `cases`.
-/
import Mathlib

namespace E138Guide

/-- Toy state: a shared limit, and the water level of each of four tanks. -/
structure Tanks where
  limit : ℕ
  level : Fin 4 → ℕ

/-- Toy start: limit 5, all tanks empty. -/
def Start (t : Tanks) : Prop := t.limit = 5 ∧ ∀ i, t.level i = 0

/-- Toy steps: add one unit to tank `k` while it is below the limit, or raise the limit. -/
inductive Pump (t : Tanks) : Tanks → Prop
  | fill (k : Fin 4) (h : t.level k < t.limit) :
      Pump t { limit := t.limit, level := Function.update t.level k (t.level k + 1) }
  | raise (h : t.limit < 100) : Pump t { limit := t.limit + 1, level := t.level }

/-- A run of zero or more steps leads from a start state to `t`. -/
def CanReach (t : Tanks) : Prop := ∃ t₀, Start t₀ ∧ Relation.ReflTransGen Pump t₀ t

/-- Toy invariant: no tank is above the limit. -/
def Safe (t : Tanks) : Prop := ∀ i, t.level i ≤ t.limit

/-! # Part R · Reference entries -/

/-! ## Taking hypotheses apart -/

/-! ### R1. `obtain ⟨x, ha, hb⟩ := h` · context: `h : ∃ x, A x ∧ B x` → `x`, `ha : A x`, `hb : B x` -/
example {α : Type} (A B : α → Prop) (G : Prop) (h : ∃ x, A x ∧ B x) (g : ∀ x, A x → B x → G) : G := by
  obtain ⟨x, ha, hb⟩ := h
  exact g x ha hb

/-! `obtain` also looks through a definition: `Start t` is a name for an `∧`. -/
example (t : Tanks) (G : Prop) (h : Start t) (g : t.limit = 5 → (∀ i, t.level i = 0) → G) : G := by
  obtain ⟨hl, hz⟩ := h
  exact g hl hz

/-! ## Induction over a run -/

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

/-! ### R3. `intro i` · goal `Safe t` → context gains `i`, goal is the invariant at `i`
`Safe t` is a name for `∀ i, …`; `intro` looks through the name, so no `unfold` is needed. -/
example (t : Tanks) (g : ∀ i, t.level i ≤ t.limit) : Safe t := by
  intro i
  exact g i

/-! ## One step of the protocol -/

/-! ### R4. `cases hstep with | fill k h => ?_ | raise h => ?_` · goal list: one goal per action
The next state `t'` is replaced by what the action builds, and the guard enters the context. -/
example (t t' : Tanks) (P : Tanks → Prop) (hstep : Pump t t')
    (g₁ : ∀ k, t.level k < t.limit →
      P { limit := t.limit, level := Function.update t.level k (t.level k + 1) })
    (g₂ : t.limit < 100 → P { limit := t.limit + 1, level := t.level }) : P t' := by
  cases hstep with
  | fill k h => ?_
  | raise h => ?_
  · exact g₁ k h
  · exact g₂ h

/-! ### R5. `have hi := ih i` · context gains the invariant of the old state at `i` -/
example (t : Tanks) (i : Fin 4) (G : Prop) (ih : Safe t) (g : t.level i ≤ t.limit → G) : G := by
  have hi := ih i
  exact g hi

/-! ### R6. `simp only [Function.update_apply]` · goal: an updated function at `i` → an `if`
`Function.update f k v` is `f` with the value at `k` replaced by `v`. The lemma is
`Function.update f k v i = if i = k then v else f i`. -/
example {β : Type} (f : Fin 4 → β) (k i : Fin 4) (v : β) (P : β → Prop)
    (g : P (if i = k then v else f i)) : P (Function.update f k v i) := by
  simp only [Function.update_apply]
  exact g

/-! `simp only` also reads a field off a structure literal: `{ limit := m, level := f }.limit` is `m`. -/
example (f : Fin 4 → ℕ) (m v : ℕ) (k i : Fin 4) (g : (if i = k then v else f i) ≤ m) :
    ({ limit := m, level := Function.update f k v } : Tanks).level i
      ≤ ({ limit := m, level := Function.update f k v } : Tanks).limit := by
  simp only [Function.update_apply]
  exact g

/-! ### R7. `grind` · closes a goal by case splits and equalities
It splits the `if`, uses the hypotheses, and knows that `some a = some b` means `a = b` and that
`none = some b` is false. -/
example (x : Option ℕ) (a b : ℕ) (hx : x = none) : (if a = b then some b else x) = some a ↔ a = b := by
  grind

/-! ## Using the invariant -/

/-! ### R8. `have h₁ := (h i).1 ha` · context gains the right side of `↔` at `i`
`(h i).1 : A i → B i` is the left-to-right half; `(h i).2 : B i → A i` is the other one. -/
example (A B : Fin 4 → Prop) (G : Prop) (i : Fin 4) (h : ∀ i, A i ↔ B i) (ha : A i) (g : B i → G) :
    G := by
  have h₁ := (h i).1 ha
  exact g h₁

/-! ### R9. `rw [h₁] at h₂` · context: `x` → `a` inside `h₂` -/
example {α : Type} (x a b : α) (G : Prop) (h₁ : x = a) (h₂ : x = b) (g : a = b → G) : G := by
  rw [h₁] at h₂
  exact g h₂

/-! ### R10. `exact Option.some.inj h` · closes `a = b` from `h : some a = some b` -/
example {α : Type} (a b : α) (h : some a = some b) : a = b := by
  exact Option.some.inj h

/-! # Part W · Worked combinations (on the water tanks, not the exercise's lock server) -/

/-! ### W1. The invariant holds in every reachable state: R1, R2, then R3 (start) and R4–R7 (steps) -/
theorem safe_of_canReach (t : Tanks) (ht : CanReach t) : Safe t := by
  obtain ⟨t₀, h₀, hr⟩ := ht
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · obtain ⟨hl, hz⟩ := h₀
    intro i
    simp [hl, hz]
  cases hstep with
  | fill k h => ?_
  | raise h => ?_
  · intro i
    have hi := ih i
    simp only [Function.update_apply]
    grind
  · intro i
    have hi := ih i
    simp only
    grind

/-! ### W2. A consequence, with no second induction: use W1, then R5 -/
example (t : Tanks) (ht : CanReach t) (i : Fin 4) (hi : t.level i = 7) : 7 ≤ t.limit := by
  have hsafe := safe_of_canReach t ht
  have h₁ := hsafe i
  rw [hi] at h₁
  exact h₁

end E138Guide
