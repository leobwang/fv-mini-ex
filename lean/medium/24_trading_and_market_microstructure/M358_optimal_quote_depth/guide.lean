/- Guide for M358 (Optimal quote depth under exponential fill intensity).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`G : Prop` is a goal the entry does not care about.
The guide's own object, which is NOT the exercise's:
  `twice`  the function `x ↦ x + x` (R1).
Part W: worked combinations on other numbers (`2 * t`, `t + 2`, `/ 3`, `2 / 3`).
Assumed: Lean basics (E001–E033), `ring` and `linarith`.
-/
import Mathlib

namespace M358Guide

/-- Doubling, as a named function. -/
def twice (x : ℝ) : ℝ := x + x

/-! # Part R · Reference entries -/

/-! ## Unfolding, side facts, the value at a point -/

/-! ### R1. `unfold d` · goal: every `d …` → its body, with the arguments put in -/
example (a b : ℝ) (P : ℝ → ℝ → Prop) (h : P (a + a) (b + b)) : P (twice a) (twice b) := by
  unfold twice
  exact h

/-! ### R2. `hc.ne'` · from `hc : 0 < c`, the fact `c ≠ 0` (lemma `LT.lt.ne'`) · context
Most cancellation lemmas want `c ≠ 0`; the spec gives `0 < c`. -/
example (c : ℝ) (hc : 0 < c) (G : Prop) (hg : c ≠ 0 → G) : G := by
  have h := hc.ne'
  exact hg h

/-! ### R3. `hc.le` · from `hc : 0 < c`, the fact `0 ≤ c` (lemma `LT.lt.le`) · context -/
example (c : ℝ) (hc : 0 < c) (G : Prop) (hg : 0 ≤ c → G) : G := by
  have h := hc.le
  exact hg h

/-! ### R4. `mul_one_div_cancel` · `a ≠ 0 → a * (1 / a) = 1` · goal
Write `rw [mul_one_div_cancel hc.ne']` (R2) to give it `a ≠ 0` on the spot. -/
example (c : ℝ) (hc : 0 < c) (P : ℝ → Prop) (h : P 1) : P (c * (1 / c)) := by
  rw [mul_one_div_cancel hc.ne']
  exact h

/-! ### R5. `refine ⟨h, fun x => ?_⟩` · goal `A ∧ ∀ x, B x` → `B x` for a fresh `x`
`h` proves the first conjunct now; `fun x => ?_` introduces `x` and leaves the body as the goal. -/
example (A : Prop) (B : ℝ → Prop) (ha : A) (hb : ∀ x, B x) : A ∧ ∀ x : ℝ, B x := by
  refine ⟨ha, fun x => ?_⟩
  exact hb x

/-! ## The exponential -/

/-! ### R6. `Real.add_one_le_exp` · `∀ x, x + 1 ≤ Real.exp x` · context
The tangent line at `0` lies below `exp`. Choose `x` to suit the goal: `Real.add_one_le_exp (u - 1)`
gives `u - 1 + 1 ≤ Real.exp (u - 1)`, and `linarith` reads `u - 1 + 1` as `u`. -/
example (u : ℝ) (G : Prop) (hg : u - 1 + 1 ≤ Real.exp (u - 1) → G) : G := by
  have h := Real.add_one_le_exp (u - 1)
  exact hg h

/-! ### R7. `Real.add_one_lt_exp` · `x ≠ 0 → x + 1 < Real.exp x` · context
Strict away from `x = 0`. `x` is implicit: Lean reads it off the hypothesis `hx : x ≠ 0`. -/
example (x : ℝ) (hx : x ≠ 0) (G : Prop) (hg : x + 1 < Real.exp x → G) : G := by
  have h := Real.add_one_lt_exp hx
  exact hg h

/-! ### R8. `Real.exp_add` · `Real.exp (x + y) = Real.exp x * Real.exp y` · goal
Right to left, `rw [← Real.exp_add]` merges a product of two exponentials into one. -/
example (x y : ℝ) (P : ℝ → Prop) (h : P (Real.exp (x + y))) : P (Real.exp x * Real.exp y) := by
  rw [← Real.exp_add]
  exact h

/-! ### R9. `ring_nf` under a function · it normalises the arguments of `Real.exp` too, so
`Real.exp (u - 1 + -u) = Real.exp (-1)` closes: both arguments normalise to `-1`. -/
example (u : ℝ) : Real.exp (u - 1 + -u) = Real.exp (-1) := by
  ring_nf

/-! ### R10. `Real.exp_pos` · `∀ x, 0 < Real.exp x` · context
`(Real.exp_pos _).le` is `0 ≤ Real.exp _` (R3); the `_` is filled in from where it is used. -/
example (x : ℝ) (G : Prop) (hg : 0 < Real.exp x → G) : G := by
  have h := Real.exp_pos x
  exact hg h

/-! ## Multiplying and dividing inequalities -/

/-! ### R11. `mul_le_mul_of_nonneg_right` · `b ≤ c → 0 ≤ a → b * a ≤ c * a` · closes the goal
The goal must already have the shape `b * a ≤ c * a`. -/
example (a b c : ℝ) (hbc : b ≤ c) (ha : 0 ≤ a) : b * a ≤ c * a := by
  exact mul_le_mul_of_nonneg_right hbc ha

/-! ### R12. `mul_lt_mul_of_pos_right` · `b < c → 0 < a → b * a < c * a` · closes the goal -/
example (a b c : ℝ) (hbc : b < c) (ha : 0 < a) : b * a < c * a := by
  exact mul_lt_mul_of_pos_right hbc ha

/-! ### R13. `mul_le_mul_of_nonneg_left` · `b ≤ c → 0 ≤ a → a * b ≤ a * c` · context
With a hypothesis `ha : 0 ≤ a` to pass, `a` is known and no type ascription is needed. -/
example (a b c : ℝ) (hbc : b ≤ c) (ha : 0 ≤ a) (G : Prop) (hg : a * b ≤ a * c → G) : G := by
  have h := mul_le_mul_of_nonneg_left hbc ha
  exact hg h

/-! ### R14. `mul_lt_mul_of_pos_left` · `b < c → 0 < a → a * b < a * c` · context -/
example (a b c : ℝ) (hbc : b < c) (ha : 0 < a) (G : Prop) (hg : a * b < a * c → G) : G := by
  have h := mul_lt_mul_of_pos_left hbc ha
  exact hg h

/-! ### R15. `le_div_iff₀` · `0 < c → (a ≤ b / c ↔ a * c ≤ b)` · goal: the division is gone
Write `rw [le_div_iff₀ hc]` with `hc : 0 < c`. -/
example (a b c : ℝ) (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  rw [le_div_iff₀ hc]
  exact h

/-! ### R16. `lt_div_iff₀` · `0 < c → (a < b / c ↔ a * c < b)` · goal: the division is gone -/
example (a b c : ℝ) (hc : 0 < c) (h : a * c < b) : a < b / c := by
  rw [lt_div_iff₀ hc]
  exact h

/-! ### R17. `linarith` with products · a product of unknowns is one atom, whatever the order of
its factors: `a * (b * c * d)` and `a * d * c * b` are the same atom. A division inside a product
is not reordered: `a * (b / c)` and `a * b / c` are different atoms to it. -/
example (a b c d e : ℝ) (h : a * (b * c * d) ≤ a * e) : a * d * c * b ≤ a * e := by
  linarith

/-! ## Using `x ≠ y` -/

/-! ### R18. `intro h` on a goal `x ≠ y` · `x ≠ y` means `x = y → False`, so `intro` assumes
`x = y` and the goal becomes `False` -/
example (x y : ℝ) (hg : x = y → False) : x ≠ y := by
  intro h
  exact hg h

/-! ### R19. `apply hne` on the goal `False`, with `hne : x ≠ y` · goal: `False` → `x = y` -/
example (x y : ℝ) (hne : x ≠ y) (h : x = y) : False := by
  apply hne
  exact h

/-! ### R20. `eq_div_iff` · `c ≠ 0 → (a = b / c ↔ a * c = b)` · goal: the division is gone
Write `rw [eq_div_iff hc.ne']` (R2). -/
example (a b c : ℝ) (hc : 0 < c) (h : a * c = b) : a = b / c := by
  rw [eq_div_iff hc.ne']
  exact h

/-! ### R21. `rw [(L x).1]` with your own theorem `L : ∀ x, F x = V x ∧ Q x` · goal
`(L x).1` is the first conjunct, an equation, which `rw` can use. -/
example (F V : ℝ → ℝ) (Q : ℝ → Prop) (L : ∀ x, F x = V x ∧ Q x) (P : ℝ → Prop) (h : P (V 2)) :
    P (F 2) := by
  rw [(L 2).1]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A shifted tangent-line bound: R6 at `2 * t - 1`, then `linarith` -/
example (t : ℝ) : 2 * t ≤ Real.exp (2 * t - 1) := by
  have h := Real.add_one_le_exp (2 * t - 1)
  linarith

/-! ### W2. Two exponentials into one: R8, then R9 -/
example (t : ℝ) : Real.exp (t + 2) * Real.exp (-t) = Real.exp 2 := by
  rw [← Real.exp_add]
  ring_nf

/-! ### W3. Multiply by `B ≥ 0` and clear a division: R13, R15, R17 -/
example (u B : ℝ) (hu : u * 3 ≤ 5) (hB : 0 ≤ B) : B * u ≤ B * 5 / 3 := by
  have h := mul_le_mul_of_nonneg_left hu hB
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  linarith

/-! ### W4. Turn `t ≠ 2 / 3` into `3 * t - 2 ≠ 0`: R18, R19, R20, then `linarith` -/
example (t : ℝ) (ht : t ≠ 2 / 3) : 3 * t - 2 ≠ 0 := by
  intro h
  apply ht
  rw [eq_div_iff (by norm_num : (3 : ℝ) ≠ 0)]
  linarith

end M358Guide
