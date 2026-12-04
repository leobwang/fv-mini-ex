/- Guide for H204 (PTX message passing: release/acquire at GPU scope).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a counter machine `Ctr` that
adds 2 until it stops).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace H204Guide

/-- A stand-in state machine: a counter `x` and a stop bit `done`. -/
structure Ctr where
  x : ℕ
  done : Bool

/-- Its steps: add 2 while not stopped, or stop. Same shape as an instruction step relation. -/
inductive CStep : Ctr → Ctr → Prop where
  | add2 (s : Ctr) (h : s.done = false) : CStep s { s with x := s.x + 2 }
  | stop (s : Ctr) : CStep s { s with done := true }

/-- A stand-in invariant. -/
def EvenX (s : Ctr) : Prop := s.x % 2 = 0

/-! # Part R · Reference entries -/

/-! ## Indexing a list with `l[t]?` -/

/-! ### R1. `rw [List.getElem?_append] at h` · context: index into `l₁ ++ l₂` → an `if`
`(l₁ ++ l₂)[i]? = if i < l₁.length then l₁[i]? else l₂[i - l₁.length]?` -/
example {α : Type} (l₁ l₂ : List α) (i : ℕ) (x : α) (P : Prop)
    (h' : (if i < l₁.length then l₁[i]? else l₂[i - l₁.length]?) = some x → P)
    (h : (l₁ ++ l₂)[i]? = some x) : P := by
  rw [List.getElem?_append] at h
  exact h' h

/-! ### R2. `split_ifs at h with hc` · goal list: one goal per branch of the `if` in `h`
In the first goal `hc : c`, in the second `hc : ¬c`. A branch whose `h` became `none = some x`
is closed at once. -/
example {α : Type} (c : Prop) [Decidable c] (a b : Option α) (x : α) (P : Prop)
    (ha : a = some x → P) (hb : b = some x → P) (h : (if c then a else b) = some x) : P := by
  split_ifs at h with hc
  · exact ha h
  · exact hb h

/-! ### R3. `exact Or.inl h`, `exact Or.inr h` · goal: `A ∨ B` closed by a proof of one side -/
example (A B : Prop) (ha : A) : A ∨ B := by
  exact Or.inl ha

/-! ### R4. `rw [List.getElem?_singleton] at h` · context: index into `[a]` → an `if` on `i = 0` -/
example {α : Type} (a x : α) (i : ℕ) (P : Prop)
    (h' : (if i = 0 then some a else none) = some x → P) (h : [a][i]? = some x) : P := by
  rw [List.getElem?_singleton] at h
  exact h' h

/-! ### R5. `cases h` on `some a = some x` · context: `x` is replaced by `a` (or the goal closes)
For `h : none = some x` the same `cases h` closes the goal: the two sides can never be equal. -/
example {α : Type} (a : α) (x : Option α) (P : Option α → Prop) (hp : P (some a))
    (h : some a = x) : P x := by
  cases h
  exact hp

/-! ### R6. `omega` · goal: closed by linear arithmetic over ℕ/ℤ from the hypotheses
It reads `¬(a < b)`, truncated subtraction `a - b`, and contradictory facts such as `x = 1`,
`x = 0`. -/
example (t n : ℕ) (h1 : ¬t < n) (h2 : t - n = 0) : t = n := by
  omega

/-! ## Unfolding and reducing the new state -/

/-! ### R7. `dsimp only [d]` · goal: unfold `d` and reduce `{ s with … }.field`
A step's target is a structure update `{ s with x := e }`. Its field `.x` is `e` and its other
fields are `s`'s, but Lean shows `{ x := e, done := s.done }.x` until `dsimp` reduces it. -/
example (s : Ctr) (h : (s.x + 2) % 2 = 0) : EvenX { s with x := s.x + 2 } := by
  dsimp only [EvenX]
  exact h

/-! ### R8. `rw [List.getElem?_eq_none h]` · `l.length ≤ i → l[i]? = none`: goal or context -/
example {α : Type} (l : List α) (i : ℕ) (x : α) (hi : l.length ≤ i) (P : Prop)
    (h : l[i]? = some x) : P := by
  rw [List.getElem?_eq_none hi] at h
  cases h

/-! ### R9. `rcases t with _ | _ | t` · goal list: the cases t = 0, t = 1, t = t' + 2 -/
example (P : ℕ → Prop) (h0 : P 0) (h1 : P 1) (h2 : ∀ k, P (k + 2)) (t : ℕ) : P t := by
  rcases t with _ | _ | t
  · exact h0
  · exact h1
  · exact h2 t

/-! ### R10. `subst h` · context: `h : e = x` with a variable `x` → `x` replaced by `e` everywhere -/
example (x : Ctr) (P : Ctr → Prop) (hp : P ⟨1, true⟩) (h : { x := 1, done := true } = x) :
    P x := by
  subst h
  exact hp

/-! ### R11. `simp at h` with a false `h` · goal: closed
`simp` evaluates `h`; when it becomes `False` (two different constructors, two different
numerals), the goal is proved. -/
example (P : Prop) (h : (⟨1, true⟩ : Ctr).done = false) : P := by
  simp at h

/-! ## Taking a step apart -/

/-! ### R12. `obtain ⟨h1, h2, -⟩ := h` · context: a conjunction → its parts (`-` drops one) -/
example (A B C P : Prop) (hp : A → B → P) (h : A ∧ B ∧ C) : P := by
  obtain ⟨h1, h2, -⟩ := h
  exact hp h1 h2

/-! ### R13. `cases h with | c₁ x hx => … | c₂ => …` · goal list: one goal per constructor of a step
The step's source `s` stays, its target is replaced by the constructor's state. The names after
the constructor bind its arguments other than `s` (here the proof `hd`). -/
example (s s' : Ctr) (P : Ctr → Prop) (h1 : ∀ s : Ctr, s.done = false → P { s with x := s.x + 2 })
    (h2 : ∀ s : Ctr, P { s with done := true }) (h : CStep s s') : P s' := by
  cases h with
  | add2 hd => ?_
  | stop => ?_
  · exact h1 s hd
  · exact h2 s

/-! ### R14. `rcases h with h | ⟨rfl, rfl⟩` · goal list: one goal per side of `∨`; `rfl` substitutes
In the right goal, `t = n` and `x = a` substitute one side for the other everywhere. A variable is
replaced only when the other side is not one; here both sides are variables, and Lean replaces the
right-hand ones, `n` and `a`. -/
example {α : Type} (Q : ℕ → α → Prop) (t n : ℕ) (x a : α) (P : ℕ → α → Prop)
    (hq : Q t x → P t x) (ha : P n a) (h : Q t x ∨ (t = n ∧ x = a)) : P t x := by
  rcases h with h | ⟨rfl, rfl⟩
  · exact hq h
  · exact ha

/-! ## Views: `if`, `max` and `≤` -/

/-! ### R15. `rw [if_pos hc]` · goal: `if c then a else b` → `a` (given `hc : c`) -/
example {α : Type} (b : Bool) (x y : α) (hc : b = true) (P : α → Prop) (h : P x) :
    P (if b = true then x else y) := by
  rw [if_pos hc]
  exact h

/-! ### R16. `le_max_of_le_right` · `a ≤ c → a ≤ max b c`: goal closed by a bound on the right -/
example (a b c : ℕ) (h : a ≤ c) : a ≤ max b c := by
  exact le_max_of_le_right h

/-! ### R17. `le_trans` · `a ≤ b → b ≤ c → a ≤ c`: goal closed by chaining two bounds -/
example (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  exact le_trans h1 h2

/-! ### R18. `h.2.2`, `h.2.1 hb` · goal: a part of a nested `∧`, applied to its premises -/
example (A B C D : Prop) (h : A ∧ B ∧ (C → D)) (hc : C) : D := by
  exact h.2.2 hc

/-! ## Runs: `Relation.ReflTransGen` -/

/-! ### R19. `clear h` · context: `h` removed
Here `h` is used first (for the right half), then cleared before the left half. -/
example (n : ℕ) (P : ℕ → Prop) (hp : ∀ k, P k) (h : n = 2) : P n ∧ n = 2 := by
  refine ⟨?_, h⟩
  clear h
  exact hp n

/-! ### R20. `induction hs with | refl => … | tail _ hstep ih => …` · goal list: the empty run, then a run plus one step
`Relation.ReflTransGen r a b`: b is reached from a by zero or more `r` steps. -/
example {α : Type} (r : α → α → Prop) (a b : α) (P : α → Prop) (h0 : P a)
    (hr : ∀ x y, P x → r x y → P y) (hs : Relation.ReflTransGen r a b) : P b := by
  induction hs with
  | refl => ?_
  | tail _ hstep ih => ?_
  · exact h0
  · exact hr _ _ ih hstep

/-! ### R21. `.tail (.tail .refl s₁) s₂` · goal: a run, written as a term, first step innermost
`Relation.ReflTransGen.tail : ReflTransGen r a b → r b c → ReflTransGen r a c`. Inside
`refine`, `_` lets Lean compute the final state; `rfl` proves each step's side conditions. -/
example : ∃ s, Relation.ReflTransGen CStep ⟨0, false⟩ s ∧ s.x = 2 ∧ s.done = true := by
  refine ⟨_, .tail (.tail .refl (.add2 _ rfl)) (.stop _), rfl, rfl⟩

/-! ### R22. `simp [hc]` with `hc : b = false` · goal: the `if b = true` takes its `else` branch -/
example {α : Type} (b : Bool) (x y : α) (hc : b = false) (P : α → Prop) (h : P y) :
    P (if b = true then x else y) := by
  simp [hc]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The counter stays even along any run from 0: R19, R20, R13, R7, R6
`hd` mentions `s`, so it is cleared before the induction (R19); without that, `ih` would be
`b✝.done = true → EvenX b✝`, which the `add2` step (where `done = false`) cannot use. -/
example (s : Ctr) (hs : Relation.ReflTransGen CStep ⟨0, false⟩ s) (hd : s.done = true) :
    EvenX s ∧ s.done = true := by
  refine ⟨?_, hd⟩
  clear hd
  induction hs with
  | refl => rfl
  | tail _ hstep ih => ?_
  cases hstep with
  | add2 h => ?_
  | stop => exact ih
  dsimp only [EvenX] at ih ⊢
  omega

/-! ### W2. A run of the counter to x = 4, then stop: R21 -/
example : ∃ s, Relation.ReflTransGen CStep ⟨0, false⟩ s ∧ s.x = 4 ∧ s.done = true := by
  refine ⟨_, .tail (.tail (.tail .refl (.add2 _ rfl)) (.add2 _ rfl)) (.stop _), rfl, rfl⟩

end H204Guide
