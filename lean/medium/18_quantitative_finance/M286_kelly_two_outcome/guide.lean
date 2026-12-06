/- Guide for M286 (The Kelly criterion for a two-outcome bet).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `stretch a c`      the number `a + (1 - a) / c` (a stand-in for a defined quantity to unfold);
  `both_pos`         a guide-only theorem with an `∧` conclusion, to show `obtain` on a theorem.
Part W: worked combinations on these objects and on plain reals `x y a c w`.
Assumed: Lean basics (E001–E033) and M098 (the same `log x ≤ x - 1` technique for a coin).
-/
import Mathlib

namespace M286Guide

/-! # Part R · Reference entries -/

/-! ## Unfolding, dividing, splitting off facts -/

/-- A guide-only defined number. -/
noncomputable def stretch (a c : ℝ) : ℝ := a + (1 - a) / c

/-! ### R1. `div_lt_iff₀` · `0 < c → (a / c < b ↔ a < b * c)` · goal: clear a positive divisor -/
example (a b c : ℝ) (hc : 0 < c) (h : a < b * c) : a / c < b := by
  rw [div_lt_iff₀ hc]
  exact h

/-! ### R2. `div_pos` · `0 < a → 0 < b → 0 < a / b` · context gains the positivity of a quotient -/
example (a c : ℝ) (ha : 0 < a) (hc : 0 < c) : 0 < a / c := by
  have h : 0 < a / c := div_pos ha hc
  exact h

/-! ### R3. `unfold d` · goal: the defined name `d` → its body -/
example (a c : ℝ) (P : ℝ → Prop) (h : P (a + (1 - a) / c)) : P (stretch a c) := by
  unfold stretch
  exact h

/-! ### R4. `linarith` · closes a goal that follows linearly from the hypotheses -/
example (x y c : ℝ) (h1 : x < y) (h2 : c / 2 ≤ x) : c / 2 < y := by
  linarith

/-- A guide-only theorem with two conclusions. -/
theorem both_pos (x : ℝ) (hx : 1 < x) : 0 < x - 1 ∧ 0 < x := by
  constructor
  · linarith
  · linarith

/-! ### R5. `obtain ⟨h1, h2⟩ := thm args` · context gains both halves of an earlier theorem's `∧` -/
example (x : ℝ) (hx : 1 < x) (G : Prop) (k : 0 < x - 1 → 0 < x → G) : G := by
  obtain ⟨h1, h2⟩ := both_pos x hx
  exact k h1 h2

/-! ### R6. `field_simp` · goal: denominators cleared, using the `≠ 0` / `0 <` facts in context
It usually leaves a polynomial identity for `ring`. -/
example (x c : ℝ) (hc : 0 < c) : 1 + c * (x - 1 / c) = c * x := by
  field_simp
  ring

/-! ### R7. `positivity` · closes `0 < e` / `0 ≤ e` built from positive pieces
It reads hypotheses `0 < v`, `0 ≤ u` about the variables. -/
example (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) : 0 < v + u * v := by
  positivity

/-! ## Proving `≠` -/

/-! ### R8. `intro h` on `a ≠ b`, then `apply hv` on `False`
`a ≠ b` means `a = b → False`, so `intro` adds `h : a = b`. With `hv : v ≠ 0`, `apply hv` turns
the goal `False` into `v = 0`. -/
example (u v : ℝ) (k : u = 1 → v = 0) (hv : v ≠ 0) : u ≠ 1 := by
  intro h
  apply hv
  exact k h

/-! ### R9. `div_eq_one_iff_eq` · `b ≠ 0 → (a / b = 1 ↔ a = b)` · hypothesis rewritten -/
example (x y : ℝ) (hy : y ≠ 0) (h : x / y = 1) : x = y := by
  rw [div_eq_one_iff_eq hy] at h
  exact h

/-! ### R10. `.ne` and `.ne'` · from `hx : 0 < x`: `hx.ne : 0 ≠ x` and `hx.ne' : x ≠ 0` -/
example (x : ℝ) (hx : 0 < x) (G : Prop) (k : 0 ≠ x → x ≠ 0 → G) : G := by
  have h1 := hx.ne
  have h2 := hx.ne'
  exact k h1 h2

/-! ## Logarithms -/

/-! ### R11. `Real.log_le_sub_one_of_pos` · `0 < x → Real.log x ≤ x - 1` · context gains the bound -/
example (x : ℝ) (hx : 0 < x) (G : Prop) (k : Real.log x ≤ x - 1 → G) : G := by
  have g := Real.log_le_sub_one_of_pos hx
  exact k g

/-! ### R12. `Real.log_lt_sub_one_of_pos` · `0 < x → x ≠ 1 → Real.log x < x - 1` · strict bound -/
example (x : ℝ) (hx : 0 < x) (hx1 : x ≠ 1) (G : Prop) (k : Real.log x < x - 1 → G) : G := by
  have g := Real.log_lt_sub_one_of_pos hx hx1
  exact k g

/-! ### R13. `Real.log_div` · `x ≠ 0 → y ≠ 0 → Real.log (x / y) = Real.log x - Real.log y`
Used `at g`: the hypothesis `g` is rewritten. -/
example (x y c : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (g : Real.log (x / y) ≤ c) :
    Real.log x - Real.log y ≤ c := by
  rw [Real.log_div hx hy] at g
  exact g

/-! ## Weighting bounds and finishing -/

/-! ### R14. `mul_le_mul_of_nonneg_left` · `b ≤ c → 0 ≤ a → a * b ≤ a * c` · multiply a bound by a weight -/
example (u v a : ℝ) (h : u ≤ v) (ha : 0 ≤ a) (G : Prop) (k : a * u ≤ a * v → G) : G := by
  have g := mul_le_mul_of_nonneg_left h ha
  exact k g

/-! ### R15. `mul_lt_mul_of_pos_left` · `b < c → 0 < a → a * b < a * c` · strict version -/
example (u v a : ℝ) (h : u < v) (ha : 0 < a) (G : Prop) (k : a * u < a * v → G) : G := by
  have g := mul_lt_mul_of_pos_left h ha
  exact k g

/-! ### R16. `linarith [t₁, t₂]` · closes the goal using the extra facts `tᵢ` as well
`linarith` multiplies out products such as `a * (v - 1)`, then treats each product of variables
(`a * v`) as one unknown. It never multiplies two hypotheses itself: pass the products. -/
example (u v a : ℝ) (h : u ≤ v - 1) (ha : 0 ≤ a) : a * u + a ≤ a * v := by
  linarith [mul_le_mul_of_nonneg_left h ha]

/-! ### R17. Apply a theorem at a point: `thm 0 le_rfl one_pos`
Give its arguments in order; a hypothesis argument takes a proof: `le_rfl : 0 ≤ 0`,
`one_pos : 0 < 1`. -/
example (Q : ℝ → Prop) (thm : ∀ x : ℝ, 0 ≤ x → x < 1 → Q x) (G : Prop) (k : Q 0 → G) : G := by
  have h := thm 0 le_rfl one_pos
  exact k h

/-! ### R18. `simp [d]` at a zero argument · `x * 0`, `1 + 0`, `1 - 0` and `Real.log 1` (`Real.log_one`)
all become `0` or `1`, so a log term at `0` vanishes. -/
example (c : ℝ) (P : ℝ → Prop) (h : P 0) : P (c * Real.log (1 + c * 0)) := by
  simp
  exact h

/-! ### R19. `nlinarith` · like `linarith`, but also multiplies pairs of hypotheses
Use it when the goal needs a product of two facts, such as `0 ≤ x` times `a ≤ c`. -/
example (x a c : ℝ) (hx : 0 ≤ x) (h : a ≤ c) : x * a ≤ x * c := by
  nlinarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Unfold a defined number, clear its denominator, finish with `ring`: R3, R6 -/
example (a c : ℝ) (hc : 0 < c) : c * stretch a c - a * c = 1 - a := by
  unfold stretch
  field_simp
  ring

/-! ### W2. `field_simp` needs every denominator's `≠ 0` / `0 <` fact in context
Without `0 < 1 - a`, it leaves the `1 - a` in a denominator; after adding it, it clears it. -/
example (a c y : ℝ) (hc : 0 < c) (ha1 : a < 1) :
    (1 - a) * (y / ((1 - a) * c)) + y = y * (1 + c) / c := by
  field_simp
  have ha : 0 < 1 - a := by linarith
  field_simp

/-! ### W3. A weighted log-ratio bound: R11, R13, R14 -/
example (x y w : ℝ) (hx : 0 < x) (hy : 0 < y) (hw : 0 ≤ w) :
    w * (Real.log x - Real.log y) ≤ w * (x / y - 1) := by
  have g := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at g
  exact mul_le_mul_of_nonneg_left g hw

/-! ### W4. The strict version needs the ratio `≠ 1`: R8, R9, R10, then R12, R13 -/
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    Real.log x - Real.log y < x / y - 1 := by
  have hne : x / y ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hy.ne'] at h
    apply hxy
    exact h
  have g := Real.log_lt_sub_one_of_pos (div_pos hx hy) hne
  rw [Real.log_div hx.ne' hy.ne'] at g
  exact g

/-! ### W5. Two log bounds with weights `1 / 3` and `2 / 3`, closed by `linarith`: R11, R16
The right-hand sides `(x - 1) / 3 + 2 * (y - 1) / 3` add up to `0` when `x + 2 y = 3`. -/
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hsum : x + 2 * y = 3) :
    Real.log x / 3 + 2 * Real.log y / 3 ≤ 0 := by
  have g1 := Real.log_le_sub_one_of_pos hx
  have g2 := Real.log_le_sub_one_of_pos hy
  linarith

end M286Guide
