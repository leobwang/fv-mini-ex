/- Guide for E155 (The risk-neutral probability of a binomial step).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a discount factor, an
interpolation weight).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E155Guide

/-! # Part R · Reference entries -/

/-! ## Opening a definition -/

/-! ### R1. `unfold D` · goal: the name `D` → its body
A definition that divides real numbers must be marked `noncomputable`: Lean cannot run real
division, but it can reason about it. -/
noncomputable def half (x : ℝ) : ℝ := x / 2
example (x : ℝ) (P : ℝ → Prop) (h : P (x / 2)) : P (half x) := by
  unfold half
  exact h

/-! ## A nonzero denominator from a strict inequality -/

/-! ### R2. `hab.ne'` (lemma `LT.lt.ne'`) · `a < b → b ≠ a` · context gains `b ≠ a`
The prime means the sides are swapped: `hab.ne` would give `a ≠ b`. -/
example {α : Type} [Preorder α] (a b : α) (hab : a < b) (P : Prop) (h : b ≠ a → P) : P := by
  have hne : b ≠ a := hab.ne'
  exact h hne

/-! ### R3. `sub_ne_zero.2` · `a ≠ b → a - b ≠ 0` · context gains `a - b ≠ 0`
`sub_ne_zero` is the iff `a - b ≠ 0 ↔ a ≠ b`; `.2` uses it right to left. -/
example {G : Type} [AddGroup G] (a b : G) (hab : a ≠ b) (P : Prop) (h : a - b ≠ 0 → P) : P := by
  have hsub : a - b ≠ 0 := sub_ne_zero.2 hab
  exact h hsub

/-! ## Clearing denominators -/

/-! ### R4. `field_simp` · goal: every division by a denominator known to be nonzero is cleared
It looks for `hb : b ≠ 0` in the context, multiplies both sides by `b` and simplifies. -/
example {K : Type} [Field K] (a b c : K) (hb : b ≠ 0) (h : a + b * c = b) : a / b + c = 1 := by
  field_simp
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Discounting undoes one period of growth: R1, `have`, R4 (`field_simp` closes it) -/
noncomputable def disc (r x : ℝ) : ℝ := x / (1 + r)
example (r s : ℝ) (hr : 0 < 1 + r) : disc r (s * (1 + r)) = s := by
  unfold disc
  have h : 1 + r ≠ 0 := hr.ne'
  field_simp

/-! ### W2. One minus an interpolation weight: R1, R2 → R3, R4, then `ring` -/
noncomputable def w (a b x : ℝ) : ℝ := (x - a) / (b - a)
example (a b x : ℝ) (hab : a < b) : 1 - w a b x = (b - x) / (b - a) := by
  unfold w
  have h : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  field_simp
  ring

end E155Guide
