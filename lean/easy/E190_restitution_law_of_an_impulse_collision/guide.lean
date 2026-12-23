/- Guide for E190 (Newton's restitution law for a 1-D impulse collision).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on a function that is NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

namespace E190Guide

/-! # Part R · Reference entries -/

/-! ## Unfolding a definition that returns a pair -/

/-! ### R1. `simp only [share]` · goal: a defined function → its body, with the `let` value put in place -/
noncomputable def share (a b : ℝ) : ℝ × ℝ :=
  let s := a + b
  (a / s, b / s)
example (a b : ℝ) (P : ℝ × ℝ → Prop) (h : P (a / (a + b), b / (a + b))) : P (share a b) := by
  simp only [share]
  exact h

/-! ### R2. Component of a pair: `simp only []` · goal: `(a, b).1` → `a`, `(a, b).2` → `b`
`simp only [f]` does this by itself when unfolding `f` produces the pair. -/
example {α β : Type} (a : α) (b : β) (P : α → β → Prop) (h : P a b) : P (a, b).1 (a, b).2 := by
  simp only []
  exact h

/-! ## Fractions -/

/-! ### R3. `field_simp` · goal: denominators cleared
It must know that each denominator is nonzero. From `ha : 0 < a` and `hb : 0 < b` in the context it finds
`a ≠ 0`, `b ≠ 0` and `a + b ≠ 0` by itself. -/
example (a b c x : ℝ) (ha : 0 < a) (hb : 0 < b) (h : c = (a + b) * x) : c / (a + b) = x := by
  field_simp
  exact h

/-! ### R4. `ring` · closes an identity between polynomials -/
example (a b x y : ℝ) : (x + y) * a - (x * a - b * y) = y * (a + b) := by
  ring

/-! # Part W · Worked combinations (not the exercise's function) -/

/-! ### W1. R1 and R2 in one step, then R3, then R4
`share a b` gives the fractions of the total `a + b`; they weight `x + b` and `x - a` to average `x`. -/
example (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (share a b).1 * (x + b) + (share a b).2 * (x - a) = x := by
  simp only [share]
  field_simp
  ring

/-! ### W2. Why positivity is needed: in Lean `x / 0 = 0`, so with `a + b = 0` the fractions do not add to 1 -/
example : (share 0 0).1 + (share 0 0).2 ≠ 1 := by
  simp only [share]
  norm_num

end E190Guide
