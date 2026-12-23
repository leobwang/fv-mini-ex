/- Guide for M388 (Scalar LQR, one step: completing the square gives the Riccati update).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P (…)` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`, and a
plain `G : Prop` is a goal the step leaves alone. A hypothesis `h` or `g` in an entry is only there to finish
the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (fusing two sensor readings).
Assumed: Lean basics.
-/
import Mathlib

namespace M388Guide

/-! # Part R · Reference entries -/

/-! ## Signs -/

/-! ### R1. `positivity` · closes `0 < e` or `0 ≤ e`, reading the sign off the shape of `e`
It uses sign facts about single variables from the context, and knows that an even power is `≥ 0`. -/
example (m n t : ℝ) (hm : 0 < m) (hn : 0 ≤ n) : 0 < m + n * t ^ 2 := by
  positivity

/-! ### R2. `have h : 0 < d := by positivity` · context gains the sign of a denominator -/
example (m n t : ℝ) (hm : 0 < m) (hn : 0 ≤ n) (G : Prop) (g : 0 < m + n * t ^ 2 → G) : G := by
  have h : 0 < m + n * t ^ 2 := by positivity
  exact g h

/-! ## Equations with fractions -/

/-- a function with a denominator, for R3 and R6 -/
noncomputable def share (m n : ℝ) : ℝ := m / (m + n)

/-! ### R3. `unfold f` · goal: every `f …` → its body -/
example (m n : ℝ) (P : ℝ → Prop) (h : P (m / (m + n))) : P (share m n) := by
  unfold share
  exact h

/-! ### R4. `field_simp` · goal: an equation with `/ d` → one without; needs `d ≠ 0` -/
example (a b c d : ℝ) (hd : 0 < d) (h : a * d - b ^ 2 = d * c) : a - b ^ 2 / d = c := by
  field_simp
  exact h

/-! ### R5. `ring` · closes an equation between polynomials -/
example (a b d : ℝ) : (a * d + b) ^ 2 = d * (a ^ 2 * d + 2 * a * b) + b ^ 2 := by
  ring

/-! ## Using an equation you have proved -/

/-! ### R6. `rw [T hm hn]` · goal: the left side of the theorem `T` → its right side
The hypotheses of `T` are given; Lean finds the other arguments by matching the goal. -/
theorem share_eq {m n : ℝ} (hm : 0 < m) (hn : 0 ≤ n) (y : ℝ) :
    share m n * y = y - n * y / (m + n) := by
  have hd : 0 < m + n := by positivity
  unfold share
  field_simp
  ring

example (m n z : ℝ) (hm : 0 < m) (hn : 0 ≤ n) (P : ℝ → Prop) (h : P (z - n * z / (m + n))) :
    P (share m n * z) := by
  rw [share_eq hm hn]
  exact h

/-! ### R7. `linarith` · closes a linear goal `≤`, `<` or `=` from the hypotheses
A product of variables, such as `m * t ^ 2`, counts as one unknown. -/
example (a m t : ℝ) (h : 0 ≤ m * t ^ 2) : a ≤ a + m * t ^ 2 := by
  linarith

example (a m t : ℝ) (h : a + m * t ^ 2 = a) : m * t ^ 2 = 0 := by
  linarith

/-! ## An `↔`, and a product that is zero -/

/-! ### R8. `constructor` · goal `A ↔ B` → two goals; `intro h` then assumes the left side of each -/
example (A B : Prop) (g1 : A → B) (g2 : B → A) : A ↔ B := by
  constructor
  · intro h
    exact g1 h
  · intro h
    exact g2 h

/-! The same first step with both new goals left open. -/
example (A B : Prop) (g1 : A → B) (g2 : B → A) : A ↔ B := by
  constructor
  exacts [g1, g2]

/-! ### R9. `mul_eq_zero` · `a * b = 0 ↔ a = 0 ∨ b = 0`; `at h` rewrites the hypothesis -/
example (a b : ℝ) (G : Prop) (h : a * b = 0) (g : a = 0 ∨ b = 0 → G) : G := by
  rw [mul_eq_zero] at h
  exact g h

/-! ### R10. `h.resolve_left ha` · context gains the right side of `h`; `ha.ne'` turns `0 < a` into `a ≠ 0` -/
example (a b : ℝ) (G : Prop) (ha : 0 < a) (h : a = 0 ∨ b = 0) (g : b = 0 → G) : G := by
  have h1 := h.resolve_left ha.ne'
  exact g h1

/-! ### R11. `sq_eq_zero_iff` · `t ^ 2 = 0 ↔ t = 0` -/
example (t : ℝ) (G : Prop) (h : t ^ 2 = 0) (g : t = 0 → G) : G := by
  rw [sq_eq_zero_iff] at h
  exact g h

/-! # Part W · Worked combinations (not the exercise's objects)

Two sensors measure the same length and report `y` and `z`. An estimate `v` pays `m * (v - y) ^ 2` for missing
the first and `n * (v - z) ^ 2` for missing the second. `m` and `n` say how much each sensor is trusted. -/

/-- the best estimate: the weighted average of the two readings -/
noncomputable def fuse (m n y z : ℝ) : ℝ := (m * y + n * z) / (m + n)

/-- the price that no estimate avoids -/
noncomputable def rest (m n y z : ℝ) : ℝ := m * y ^ 2 + n * z ^ 2 - (m * y + n * z) ^ 2 / (m + n)

/-! ### W1. Completing the square with a denominator: R2, R3, R4, R5 -/
theorem fuse_square {m n : ℝ} (hm : 0 < m) (hn : 0 ≤ n) (y z v : ℝ) :
    m * (v - y) ^ 2 + n * (v - z) ^ 2 = rest m n y z + (m + n) * (v - fuse m n y z) ^ 2 := by
  have hd : 0 < m + n := by positivity
  unfold rest fuse
  field_simp
  ring

/-! ### W2. A square that costs nothing is zero: R7, R9, R10, R11, R7 -/
example (c m s t : ℝ) (hm : 0 < m) (h : c + m * (s - 5 * t) ^ 2 = c) : s = 5 * t := by
  have h0 : m * (s - 5 * t) ^ 2 = 0 := by linarith
  rw [mul_eq_zero] at h0
  have h1 := h0.resolve_left hm.ne'
  rw [sq_eq_zero_iff] at h1
  linarith

/-! ### W3. The sign of a difference: write it without `-` first (R2, R4, R5), then R1 -/
example (m n : ℝ) (hm : 0 < m) (hn : 0 ≤ n) : 0 ≤ m - m ^ 2 / (m + n) := by
  have hd : 0 < m + n := by positivity
  have hform : m - m ^ 2 / (m + n) = m * n / (m + n) := by
    field_simp
    ring
  rw [hform]
  positivity

end M388Guide
