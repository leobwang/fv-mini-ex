/- Guide for M355 (Glosten-Milgrom: the competitive ask breaks even).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `avg`    the midpoint `(a + b) / 2` of two prices;
  `share`  the fraction `x / (x + y)` of a volume that is `x` (for example the buy side of a day).
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), `ring` and `linarith`.
-/
import Mathlib

namespace M355Guide

/-- The midpoint of two prices. -/
noncomputable def avg (a b : ℝ) : ℝ := (a + b) / 2

/-- The fraction of the total volume `x + y` that is `x`. -/
noncomputable def share (x y : ℝ) : ℝ := x / (x + y)

/-! # Part R · Reference entries -/

/-! ## Unfolding definitions -/

/-! ### R1. `unfold d` · goal: the name `d` → its body
`unfold d₁ d₂` unfolds several names; each must occur in the goal, or `unfold` fails. -/
example (x y : ℝ) (P : ℝ → Prop) (h : P (x / (x + y))) : P (share x y) := by
  unfold share
  exact h

/-! ## Positivity of a denominator -/

/-! ### R2. `nlinarith` · closes an (in)equality that needs products of two hypotheses
It multiplies pairs of hypotheses (here `0 ≤ x` with `1 - y ≥ 0`, …) and then runs `linarith`.
`positivity` is no substitute for a strict `0 < a + b` when neither `a` nor `b` is known to be
strictly positive: it then proves only `0 ≤ a + b`. -/
example (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy1 : y ≤ 1) : x * y ≤ 1 := by
  nlinarith

/-! ## Clearing a denominator -/

/-! ### R3. `field_simp` · goal: multiplies out every `/ d`, given `0 < d` (or `d ≠ 0`) in the context
Without that fact it leaves the `/ d` in place, and `ring` cannot cancel it. -/
example (a x d : ℝ) (hd : 0 < d) : a * (x / d - a) + x = a * x / d + x - a ^ 2 := by
  field_simp
  ring

/-! ## Using an earlier theorem, then rearranging -/

/-! ### R4. `have h := thm a b hab` · context gains `thm`'s statement at the arguments `a b`
An earlier theorem is a function: give it the explicit variables, then the hypotheses, in the order
of its statement. The theorem `avg_le` here is the guide's own. -/
theorem avg_le (a b : ℝ) (hab : a ≤ b) : avg a b ≤ b := by
  unfold avg
  linarith

example (x y : ℝ) (hxy : x ≤ y) (G : Prop) (hg : avg x y ≤ y → G) : G := by
  have h := avg_le x y hxy
  exact hg h

/-! ### R5. `simp only [d] at h ⊢` · a hypothesis and the goal: `d` → its body, wherever it occurs
Unlike `unfold d at h ⊢`, it does not fail when `d` is missing from one of the places. -/
example (a b : ℝ) (P : ℝ → Prop) (G : Prop) (h : P (avg a b)) (hg : P ((a + b) / 2) → G) : G := by
  simp only [avg] at h ⊢
  exact hg h

/-! ### R6. `linear_combination h` · closes `L = R` when `L - R` is `h`'s left minus right side
Checked by `ring`. Write `linear_combination c * h` for a multiple `c` of `h`. It does not unfold
definitions: unfold them in `h` and in the goal first (R5). -/
example (a b m : ℝ) (h : a + b = 2 * m) : b - m = m - a := by
  linear_combination h

/-! ## Inequalities with a positive denominator -/

/-! ### R7. `le_div_iff₀` · `0 < c → (a ≤ b / c ↔ a * c ≤ b)` · goal -/
example (a b c : ℝ) (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  rw [le_div_iff₀ hc]
  exact h

/-! ### R8. `div_le_iff₀` · `0 < c → (b / c ≤ a ↔ b ≤ a * c)` · goal -/
example (a b c : ℝ) (hc : 0 < c) (h : b ≤ a * c) : b / c ≤ a := by
  rw [div_le_iff₀ hc]
  exact h

/-! ## Building a nonnegative product -/

/-! ### R9. `mul_nonneg` · `0 ≤ a → 0 ≤ b → 0 ≤ a * b` · context gains the product fact -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ a * b → False) : False := by
  have h := mul_nonneg ha hb
  exact hg h

/-! ### R10. `sub_nonneg.2` · `sub_nonneg : 0 ≤ a - b ↔ b ≤ a`; `.2` turns `b ≤ a` into `0 ≤ a - b` -/
example (a b : ℝ) (hab : a ≤ b) (hg : 0 ≤ b - a → False) : False := by
  have h := sub_nonneg.2 hab
  exact hg h

/-! ### R11. `hab.le` · `a < b` → `a ≤ b` (the lemma `LT.lt.le`, written as a field of `hab`) -/
example (a b : ℝ) (hab : a < b) (hg : a ≤ b → False) : False := by
  have h := hab.le
  exact hg h

/-! ### R12. `linarith` with products · closes a goal that is linear once every product is expanded
A product of unknowns such as `a * x` counts as one atom, so `h : 0 ≤ a * (x - y)` is read as
`0 ≤ a * x - a * y`. -/
example (a x y : ℝ) (h : 0 ≤ a * (x - y)) : a * y ≤ a * x := by
  linarith

/-! ### R13. `apply mul_nonneg` · goal `0 ≤ a * b` → two goals `0 ≤ a` and `0 ≤ b` -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  apply mul_nonneg
  · exact ha
  · exact hb

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A fraction times its denominator: R1 → R3, then `ring` -/
example (x y : ℝ) (h : 0 < x + y) : (1 - share x y) * (x + y) = y := by
  unfold share
  field_simp
  ring

/-! ### W2. A fraction is at most 1: R1, R8, then `linarith` -/
example (x y : ℝ) (hy : 0 ≤ y) (h : 0 < x + y) : share x y ≤ 1 := by
  unfold share
  rw [div_le_iff₀ h]
  linarith

/-! ### W3. Unfold in a hypothesis only, then rearrange with a multiple: R5 → R6 -/
example (a b m : ℝ) (h : avg a b = m) : b = 2 * m - a := by
  simp only [avg] at h ⊢
  linear_combination 2 * h

/-! ### W4. A mixture lies above its lower end: R9, R10, then R12 -/
example (a x y : ℝ) (ha : 0 ≤ a) (hxy : y ≤ x) : y ≤ a * x + (1 - a) * y := by
  have key := mul_nonneg ha (sub_nonneg.2 hxy)
  linarith

end M355Guide
