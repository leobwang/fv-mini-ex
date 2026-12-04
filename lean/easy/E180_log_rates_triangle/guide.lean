/- Guide for E180 (Triangular arbitrage as a negative log-cycle).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a two-currency round trip).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E180Guide

/-! # Part R · Reference entries -/

/-! ## From a product of rates to a sum of logs -/

/-! ### R1. `rw [← Real.log_pos_iff]` · goal: `1 < x` → `0 < Real.log x`, plus side goal `0 ≤ x`
The lemma is `Real.log_pos_iff : 0 ≤ x → (0 < Real.log x ↔ 1 < x)`. `rw` can rewrite with an `↔`
just as with an `=`; `←` uses it right to left. Write `rw [← Real.log_pos_iff (by positivity)]`
to close the side goal on the spot (R2). -/
example (x : ℝ) (Q : Prop) (h : 0 < Real.log x ↔ Q) (hx : 0 ≤ x) : 1 < x ↔ Q := by
  rw [← Real.log_pos_iff]
  exact h
  exact hx

/-! ### R2. `positivity` · closes `0 ≤ e`, `0 < e` or `e ≠ 0` for a product of positive atoms
It reads hypotheses `hx : 0 < x` from the context for the atoms `x`, `y`, `z`. -/
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 ≤ x * y * z := by
  positivity

example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : x * y ≠ 0 := by
  positivity

/-! ### R3. `rw [Real.log_mul]` · goal: `Real.log (x * y)` → `Real.log x + Real.log y`, plus
side goals `x ≠ 0` and `y ≠ 0`
The lemma is `Real.log_mul : x ≠ 0 → y ≠ 0 → Real.log (x * y) = Real.log x + Real.log y`. Give the
two proofs as arguments, `rw [Real.log_mul hx hy]`, and no side goal is left. -/
example (x y : ℝ) (P : ℝ → Prop) (h : P (Real.log x + Real.log y)) (hx : x ≠ 0) (hy : y ≠ 0) :
    P (Real.log (x * y)) := by
  rw [Real.log_mul]
  exact h
  exact hx
  exact hy

/-! ### R4. `hx.ne'` · from `hx : 0 < x`, the proof of `x ≠ 0` (lemma `LT.lt.ne'`)
`hx.ne` would prove `0 ≠ x` instead; the prime flips the sides. -/
example (x : ℝ) (hx : 0 < x) : x ≠ 0 := by
  exact hx.ne'

/-! ## An `↔` between two inequalities -/

/-! ### R5. `constructor` on `A ↔ B` · goal list: one goal → `A → B` and `B → A` -/
example (A B : Prop) (h₁ : A → B) (h₂ : B → A) : A ↔ B := by
  constructor
  exact h₁
  exact h₂

/-! ### R6. `intro h` · goal `A → B` → context gains `h : A`, goal `B` -/
example (A B : Prop) (f : A → B) : A → B := by
  intro h
  exact f h

/-! ### R7. `linarith` · closes a goal that follows linearly from the hypotheses
It treats every non-linear piece, here `Real.log u` and `Real.log v`, as an unknown number. -/
example (u v : ℝ) (h : 0 < Real.log u + Real.log v) : -Real.log u + -Real.log v < 0 := by
  linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A two-currency round trip USD → EUR → USD, with rates `x` and `y`: R1 with R2, then R3
with R4. After the last rewrite both sides are the same, so `rw` closes the goal. -/
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 1 < x * y ↔ 0 < Real.log x + Real.log y := by
  rw [← Real.log_pos_iff (by positivity)]
  rw [Real.log_mul hx.ne' hy.ne']

/-! ### W2. Both directions of an `↔` by `linarith`: R5, then R6 and R7 on each goal.
`all_goals t` runs `t` on every open goal; the three lines do what
`constructor <;> intro h <;> linarith` does in one. -/
example (u v : ℝ) : u + v < 0 ↔ 0 < -u + -v := by
  constructor
  all_goals intro h
  all_goals linarith

end E180Guide
