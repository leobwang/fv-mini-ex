/- Guide for E142 (The geometric queue-length law sums to one).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of a statement": the step changes only the part shown inside `P (…)`. `G` is
a goal the step does not touch. A hypothesis `g` in an entry is only there to finish the example.
Part W: a worked combination on an object that is NOT the exercise's (an arbitrary series).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E142Guide

/-! # Part R · Reference entries -/

/-! ## Getting a series from the library and scaling it -/

/-! ### R1. `have h := hasSum_geometric_of_lt_one h0 h1` · context gains the geometric series
The lemma is `hasSum_geometric_of_lt_one : 0 ≤ r → r < 1 → HasSum (fun n => r ^ n) (1 - r)⁻¹`. -/
example (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (G : Prop)
    (g : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ → G) : G := by
  have h := hasSum_geometric_of_lt_one h0 h1
  exact g h

/-! ### R2. `have h := hf.mul_left c` · context gains the series with every term and the sum
multiplied by `c` on the left (lemma `HasSum.mul_left`). -/
example (f : ℕ → ℝ) (s c : ℝ) (hf : HasSum f s) (G : Prop)
    (g : HasSum (fun n => c * f n) (c * s) → G) : G := by
  have h := hf.mul_left c
  exact g h

/-! ## Cancelling the constant -/

/-! ### R3. `rw [mul_inv_cancel₀] at h` · hypothesis `h`: `a * a⁻¹` → `1`, plus side goal `a ≠ 0`
The lemma is `mul_inv_cancel₀ : a ≠ 0 → a * a⁻¹ = 1`. `at h` rewrites in `h` instead of the goal.
Write `rw [mul_inv_cancel₀ (by linarith)] at h` to close the side goal on the spot (R4). -/
example (a : ℝ) (P : ℝ → Prop) (G : Prop) (g : P 1 → G) (ha : a ≠ 0) (h : P (a * a⁻¹)) : G := by
  rw [mul_inv_cancel₀] at h
  exact g h
  exact ha

/-! ### R4. `linarith` · closes `a ≠ b` when `a = b` contradicts the linear hypotheses -/
example (x : ℝ) (hx : x < 3) : 3 - x ≠ 0 := by
  linarith

/-! ### R5. `exact h` · closes the goal when `h` states it; names of bound variables do not matter -/
example (f : ℕ → ℝ) (s : ℝ) (h : HasSum (fun i => f i) s) : HasSum (fun n => f n) s := by
  exact h

/-! # Part W · Worked combination (not the exercise's object) -/

/-! ### W1. Dividing a series by its own sum: R2, then R3 and R4, then R5
The constant `s⁻¹` stands on the left here, so the cancelling lemma is the mirror image of R3's,
`inv_mul_cancel₀ : a ≠ 0 → a⁻¹ * a = 1`. -/
example (f : ℕ → ℝ) (s : ℝ) (hf : HasSum f s) (hs : 2 < s) : HasSum (fun n => s⁻¹ * f n) 1 := by
  have h := hf.mul_left s⁻¹
  rw [inv_mul_cancel₀ (by linarith)] at h
  exact h

end E142Guide
