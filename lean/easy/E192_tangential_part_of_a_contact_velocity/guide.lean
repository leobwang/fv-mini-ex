/- Guide for E192 (The tangential part of a contact velocity).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`E` is any real inner product space (a vector space with a dot product); the plane is one.
Part W: a worked combination on vectors that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

open scoped InnerProductSpace

namespace E192Guide

/-! # Part R · Reference entries -/

/-! ## Unfolding a definition -/

/-! ### R1. `rw [g]` for a defined `g` · goal: `g x y` → the body of `g` at `x`, `y` -/
def g (x y : ℝ) : ℝ := x + 2 * y
example (x y : ℝ) (P : ℝ → Prop) (h : P (x + 2 * y)) : P (g x y) := by
  rw [g]
  exact h

/-! ## Expanding an inner product -/

/-! ### R2. `inner_sub_right` · `⟪a, b - c⟫ = ⟪a, b⟫ - ⟪a, c⟫` · goal -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c : E) (P : ℝ → Prop)
    (h : P (⟪a, b⟫_ℝ - ⟪a, c⟫_ℝ)) : P ⟪a, b - c⟫_ℝ := by
  rw [inner_sub_right]
  exact h

/-! ### R3. `inner_smul_right` · `⟪a, r • b⟫ = r * ⟪a, b⟫` · goal: `•` becomes `*` -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) (r : ℝ) (P : ℝ → Prop)
    (h : P (r * ⟪a, b⟫_ℝ)) : P ⟪a, r • b⟫_ℝ := by
  rw [inner_smul_right]
  exact h

/-! ## From inner product to norm -/

/-! ### R4. `real_inner_self_eq_norm_sq` · `⟪a, a⟫ = ‖a‖ ^ 2` · goal -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : E) (P : ℝ → Prop)
    (h : P (‖a‖ ^ 2)) : P ⟪a, a⟫_ℝ := by
  rw [real_inner_self_eq_norm_sq]
  exact h

/-! ### R5. `rw [ha]` with `ha : ‖a‖ = r` · goal: the norm becomes its known value -/
example {E : Type} [NormedAddCommGroup E] (a : E) (r : ℝ) (ha : ‖a‖ = r) (P : ℝ → Prop)
    (h : P (r ^ 2)) : P (‖a‖ ^ 2) := by
  rw [ha]
  exact h

/-! ## Finishing -/

/-! ### R6. `ring` · closes an identity of real numbers; an inner product counts as an unknown number -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) :
    ⟪a, b⟫_ℝ * 2 ^ 2 - 4 * ⟪a, b⟫_ℝ = 0 := by
  ring

/-! # Part W · Worked combination (not the exercise's vectors) -/

/-! ### W1. A vector of length 2 against `3 • a - b`: R2, R3, R4, R5, then R6 -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) (ha : ‖a‖ = 2) :
    ⟪a, (3 : ℝ) • a - b⟫_ℝ = 12 - ⟪a, b⟫_ℝ := by
  rw [inner_sub_right]
  rw [inner_smul_right]
  rw [real_inner_self_eq_norm_sq]
  rw [ha]
  ring

end E192Guide
