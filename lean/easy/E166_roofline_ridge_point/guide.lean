/- Guide for E166 (Roofline: the ridge point).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`G` is a goal that the entry does not touch, and `k` a hypothesis that finishes it.
Part W: worked combinations on objects that are NOT the exercise's (a per-unit cost `x / n` and a
capped value `min c (x + 1)`).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E166Guide

/-- A value capped at `c`. -/
def capped (c x : ℝ) : ℝ := min c (x + 1)

/-- A cost `x` shared out over `n` units. -/
noncomputable def perUnit (x n : ℝ) : ℝ := x / n

/-! # Part R · Reference entries -/

/-! ## Unfolding a definition: in the goal, or in a hypothesis -/

/-! ### R1. `rw [D]` · goal: the defined name `D`, applied to all its arguments → its body -/
example (c x : ℝ) (P : ℝ → Prop) (h : P (min c (x + 1))) : P (capped c x) := by
  rw [capped]
  exact h

/-! ### R2. `rw [D] at h` · context: the same unfolding inside the hypothesis `h`; goal unchanged -/
example (x n b : ℝ) (G : Prop) (k : x / n ≤ b → G) (h : perUnit x n ≤ b) : G := by
  rw [perUnit] at h
  exact k h

/-! ## Clearing a division in an inequality (the divisor must be positive) -/

/-! ### R3. `rw [div_le_iff₀ hc] at h` · context: `a / c ≤ b` → `a ≤ b * c`
`div_le_iff₀ : 0 < c → (a / c ≤ b ↔ a ≤ b * c)`. The product comes out as `b * c`, divisor last. -/
example (a b c : ℝ) (hc : 0 < c) (G : Prop) (k : a ≤ b * c → G) (h : a / c ≤ b) : G := by
  rw [div_le_iff₀ hc] at h
  exact k h

/-! ### R4. `rw [le_div_iff₀ hc] at h` · context: `a ≤ b / c` → `a * c ≤ b`
`le_div_iff₀ : 0 < c → (a ≤ b / c ↔ a * c ≤ b)`. Again the divisor comes last. -/
example (a b c : ℝ) (hc : 0 < c) (G : Prop) (k : a * c ≤ b → G) (h : a ≤ b / c) : G := by
  rw [le_div_iff₀ hc] at h
  exact k h

/-! ### R5. `rw [mul_comm] at h` · context: the first product `a * b` in `h` → `b * a`
`mul_comm : a * b = b * a`. With no arguments it rewrites the first product it finds. -/
example (a b d : ℝ) (G : Prop) (k : d ≤ b * a → G) (h : d ≤ a * b) : G := by
  rw [mul_comm] at h
  exact k h

/-! ## Which side a `min` takes -/

/-! ### R6. `exact min_eq_left h` · closes `min a b = a` from `h : a ≤ b`
`min_eq_left : a ≤ b → min a b = a`. `h` must be exactly `a ≤ b`, with the same `a` and `b`. -/
example {α : Type} [LinearOrder α] (a b : α) (h : a ≤ b) : min a b = a := by
  exact min_eq_left h

/-! ### R7. `exact min_eq_right h` · closes `min a b = b` from `h : b ≤ a`
`min_eq_right : b ≤ a → min a b = b`. -/
example {α : Type} [LinearOrder α] (a b : α) (h : b ≤ a) : min a b = b := by
  exact min_eq_right h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A hypothesis about `perUnit`, rewritten step by step: R2, R4, R5 -/
example (y n x : ℝ) (hn : 0 < n) (h : x ≤ perUnit y n) : n * x ≤ y := by
  rw [perUnit] at h
  rw [le_div_iff₀ hn] at h
  rw [mul_comm] at h
  exact h

/-! ### W2. A capped value below its cap: R1, then R7 -/
example (c x : ℝ) (h : x + 1 ≤ c) : capped c x = x + 1 := by
  rw [capped]
  exact min_eq_right h

end E166Guide
