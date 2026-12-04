/- Guide for M356 (Kyle: the insider's best response to linear pricing).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `coinMean`  the average of `g true` and `g false` over one fair coin (R2, W1);
  `bump`      `2` on `true`, `0` on `false` (R2).
Part W: worked combinations on these objects and on other quadratics (concrete numbers).
Assumed: Lean basics (E001–E033), `ring` (E034) and `linarith` (E035).
-/
import Mathlib

namespace M356Guide

/-- The average of `g` over one fair coin. -/
noncomputable def coinMean (g : Bool → ℝ) : ℝ := (∑ b, g b) / 2

/-- `2` on `true`, `0` on `false`. -/
noncomputable def bump (b : Bool) : ℝ := if b then 2 else 0

/-! # Part R · Reference entries -/

/-! ## Averaging over a coin -/

/-! ### R1. `Fintype.sum_bool` · `∑ b, f b = f true + f false` · goal: a sum over `Bool` → two terms
It is a `simp` lemma: `simp` applies it by itself. -/
example (f : Bool → ℝ) (P : ℝ → Prop) (h : P (f true + f false)) : P (∑ b, f b) := by
  rw [Fintype.sum_bool]
  exact h

/-! ### R2. `simp [d]` on a concrete `Bool` · goal: `if true = true then a else b` → `a`
A def written `if b then … else …` with `b : Bool` unfolds to `if b = true then … else …`. On `true`
or `false`, `simp` decides the condition and keeps one branch. -/
example (P : ℝ → Prop) (h : P 2 ∧ P 0) : P (bump true) ∧ P (bump false) := by
  simp only [bump]
  simp
  exact h

/-! ## Clearing denominators -/

/-! ### R3. `field_simp` · goal: every `/` cleared, both sides multiplied out to one fraction-free equation
It must know each denominator is not zero; a hypothesis `hc : 0 < c` in the context is enough.
What is left is usually a ring identity for `ring`. -/
example (a c : ℝ) (hc : 0 < c) : a / (3 * c) * (c * 3) = a := by
  field_simp

example (a c : ℝ) (hc : 0 < c) : a / c * (2 * a - c * (a / c)) = a ^ 2 / c := by
  field_simp
  ring

/-! ### R4. `le_div_iff₀` · `0 < c → (a ≤ b / c ↔ a * c ≤ b)` · goal: the division is gone
Write `rw [le_div_iff₀ hc]` with `hc : 0 < c`. -/
example (a b c : ℝ) (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  rw [le_div_iff₀ hc]
  exact h

/-! ### R5. `(by positivity)` · proves a side condition `0 < e` or `e ≠ 0` on the spot
`positivity` proves `0 < e`, `0 ≤ e` or `e ≠ 0` when `e` is built from positive pieces; it uses
hypotheses `0 < c` in the context for the variables. -/
example (c : ℝ) (hc : 0 < c) : 0 < 4 * c := by
  positivity

example (c : ℝ) (hc : 0 < c) : 4 * c ≠ 0 := by
  positivity

/-! ## Completing the square -/

/-! ### R6. `nlinarith [sq_nonneg e]` · closes a polynomial inequality once the square `e ^ 2 ≥ 0`
is given as a hint. `sq_nonneg e : 0 ≤ e ^ 2`. Pick `e` so that `e ^ 2` expands to the gap between
the two sides; then what is left is linear in the products, and `nlinarith` finds it. -/
example (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-! ## Iff, antisymmetry and squares equal to zero -/

/-! ### R7. `constructor` on `↔` · goal list: `A ↔ B` → `A → B` (case `mp`) and `B → A` (case `mpr`) -/
example (A B : Prop) (hab : A → B) (hba : B → A) : A ↔ B := by
  constructor
  · exact hab
  · exact hba

/-! ### R8. Applying a `∀` statement: `h t` · context: `h : ∀ y, Q y` gives `h t : Q t`
The same works for a theorem: `T a b` is `T` at `a, b`. With `h _`, Lean finds `t` from the
expected type. -/
example (Q : ℝ → Prop) (h : ∀ y, Q y) (t : ℝ) (G : Prop) (hg : Q t → G) : G := by
  have ht := h t
  exact hg ht

/-! ### R9. `le_antisymm` · `a ≤ b → b ≤ a → a = b` · context gains the equation -/
example (a b : ℝ) (h1 : a ≤ b) (h2 : b ≤ a) (G : Prop) (hg : a = b → G) : G := by
  have heq : a = b := le_antisymm h1 h2
  exact hg heq

/-! ### R10. `eq_div_iff` · `c ≠ 0 → (a = b / c ↔ a * c = b)` · goal or hypothesis: the division is gone
`rw [eq_div_iff hc]` on the goal, `rw [eq_div_iff hc] at h` on a hypothesis. -/
example (a b c : ℝ) (hc : c ≠ 0) (h : a * c = b) : a = b / c := by
  rw [eq_div_iff hc]
  exact h

example (a b c : ℝ) (hc : c ≠ 0) (h : a = b / c) (G : Prop) (hg : a * c = b → G) : G := by
  rw [eq_div_iff hc] at h
  exact hg h

/-! ### R11. `linear_combination k * h` · closes `L = R` when `L - R = k * (lhs - rhs of h)` by `ring`
`k` may be a number or an expression; `-h` is `k = -1`. Several hypotheses: `h₁ + 2 * h₂`. -/
example (a b : ℝ) (h : 2 * a * b = a ^ 2 + b ^ 2) : (a - b) ^ 2 = 0 := by
  linear_combination -h

/-! ### R12. `pow_eq_zero_iff` · `n ≠ 0 → (a ^ n = 0 ↔ a = 0)` · context: a square that is zero → its base
`(pow_eq_zero_iff two_ne_zero).mp h` turns `h : e ^ 2 = 0` into `e = 0`; `two_ne_zero : 2 ≠ 0`. -/
example (e : ℝ) (h : e ^ 2 = 0) (G : Prop) (hg : e = 0 → G) : G := by
  have he : e = 0 := (pow_eq_zero_iff two_ne_zero).mp h
  exact hg he

/-! ### R13. `rintro rfl` · goal `x = e → Q x` → `Q e`: introduces the equation and substitutes it
`x` must be a local variable (not a def); every `x` in the goal and context becomes the expression
`e`. (If `e` is a variable too, Lean may keep `x` and replace `e` instead.) -/
example (a c : ℝ) (Q : ℝ → Prop) (h : Q (a / c)) (x : ℝ) : x = a / c → Q x := by
  rintro rfl
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A coin average where the shock cancels: `simp` (R1, R2) then `ring`
A payoff `c + d * s` with `s = ±2`: the `±` parts cancel in the average. -/
example (c d : ℝ) : coinMean (fun b => c + d * bump b - d) = c := by
  simp [coinMean, bump]
  ring

/-! ### W2. The top of a concrete parabola, `y * (6 - y) ≤ 9`: complete the square (R6)
`9 - y * (6 - y) = (y - 3) ^ 2`. -/
example (y : ℝ) : y * (6 - y) ≤ 9 := by
  nlinarith [sq_nonneg (y - 3)]

/-! ### W3. A bound with a division: R4 with R5, then R6
`y ≤ (y ^ 2 + c ^ 2) / (2 * c)` for `c > 0`: after R4 the gap is `(y - c) ^ 2`. -/
example (c y : ℝ) (hc : 0 < c) : y ≤ (y ^ 2 + c ^ 2) / (2 * c) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (y - c)]

/-! ### W4. Equality at the top forces the point: R10, R11, R12, then `linarith`
If `y * (6 - y) = 9` then `y = 3`. -/
example (y : ℝ) (h : y * (6 - y) = 9) : y = 3 := by
  have hsq : (y - 3) ^ 2 = 0 := by linear_combination -h
  have hlin : y - 3 = 0 := (pow_eq_zero_iff two_ne_zero).mp hsq
  linarith

end M356Guide
