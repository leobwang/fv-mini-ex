/- Guide for M319 (When is LLM decode bandwidth-bound?).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`G` is a goal that the entry does not touch.
Part W: worked combinations on objects that are NOT the exercise's (E166's per-unit cost
`x / n` and capped value `min c (x + 1)`, a product bound in `x, y, z`, `y / (1 + y)`, and a sum
of `max 0 (t / d)`).
Assumed: Lean basics (E001–E033), E166 (the roofline model).
-/
import Mathlib

namespace M319Guide

/-- A value capped at `c`. -/
def capped (c x : ℝ) : ℝ := min c (x + 1)

/-- A cost `x` shared out over `n` units. -/
noncomputable def perUnit (x n : ℝ) : ℝ := x / n

/-! # Part R · Reference entries -/

/-! ## Unfolding nested definitions -/

/-! ### R1. `rw [D₁, D₂]` · goal: each defined name, outermost first, → its body
`rw [D₁, D₂]` is `rw [D₁]` then `rw [D₂]`. `D₂` only appears once `D₁` is unfolded. -/
example (y c x : ℝ) (P : ℝ → Prop) (h : P (y / min c (x + 1))) : P (perUnit y (capped c x)) := by
  rw [perUnit, capped]
  exact h

/-! ## A chain of comparisons -/

/-! ### R2. `calc _ ≤ m := ?_` / `_ = c := ?_` · goal `a ≤ c` → two goals through the middle term `m`
The first `_` is the goal's left side. Each `?_` becomes a goal; you may also write a proof there.
More steps are more `_ ≤ t := ?_` (or `<`, `=`) lines; one `<` step makes the whole chain `<`. -/
example {α : Type} [Preorder α] (a m c : α) (h₁ : a ≤ m) (h₂ : m = c) : a ≤ c := by
  calc _ ≤ m := ?_
    _ = c := ?_
  · exact h₁
  · exact h₂

/-! ## Comparing quotients -/

/-! ### R3. `apply div_le_div_of_nonneg_left` · goal `a / b ≤ a / c` → three goals
`div_le_div_of_nonneg_left : 0 ≤ a → 0 < c → c ≤ b → a / b ≤ a / c`: a larger denominator gives a
smaller quotient. -/
example (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) (hcb : c ≤ b) : a / b ≤ a / c := by
  apply div_le_div_of_nonneg_left
  exacts [ha, hc, hcb]

/-! ### R4. `positivity` · closes `0 < e` or `0 ≤ e` for `e` built from `+ * /` and positive pieces
It reads hypotheses `0 < x` for the variables. It does not prove `x < y`. -/
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 < (x * y + z) / y := by
  positivity

/-! ### R5. `le_max_right a b` · closes `b ≤ max a b`
`le_max_right : b ≤ max a b`. `exact le_max_right _ _` lets Lean find `a` and `b`; it also sees
through definitions whose body is a `max`. -/
example {α : Type} [LinearOrder α] (a b : α) : b ≤ max a b := by
  exact le_max_right a b

/-! ### R6. `rw [div_div_eq_mul_div]` · goal: `a / (b / c)` → `a * c / b`
`div_div_eq_mul_div : a / (b / c) = a * c / b`. It rewrites the first nested division it finds. -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a * c / b)) : P (a / (b / c)) := by
  rw [div_div_eq_mul_div]
  exact h

/-! ### R7. `rw [mul_comm a b]` · goal: only the product `a * b` → `b * a`
With its arguments given, `mul_comm` leaves every other product alone. -/
example (a b c d : ℝ) (P : ℝ → Prop) (h : P (c * d + b * a)) : P (c * d + a * b) := by
  rw [mul_comm a b]
  exact h

/-! ### R8. `rw [div_le_div_iff₀ hb hd]` · goal: `a / b ≤ c / d` → `a * d ≤ c * b`
`div_le_div_iff₀ : 0 < b → 0 < d → (a / b ≤ c / d ↔ a * d ≤ c * b)`: cross-multiply. -/
example (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) : a / b ≤ c / d := by
  rw [div_le_div_iff₀ hb hd]
  exact h

/-! ### R9. `linarith` · closes a goal that adds up from the hypotheses (`≤ < =` over ℝ)
It multiplies products out first, so `a * (b + c)` and `b * a + c * a` are the same to it. A product
of two unknowns is one more unknown: linarith never multiplies two hypotheses. -/
example (a b c d : ℝ) (h : a * (b + c) ≤ d) : b * a + c * a ≤ d := by
  linarith

/-! ### R10. `rw [max_eq_right h]` · goal: `max a b` → `b`, given `h : a ≤ b`
`max_eq_right : a ≤ b → max a b = b`. -/
example (a b : ℝ) (hab : a ≤ b) (P : ℝ → Prop) (h : P b) : P (max a b) := by
  rw [max_eq_right hab]
  exact h

/-! ### R11. `have k := mul_le_mul_of_nonneg_left h hc` · context gains `k : c * a ≤ c * b`
`mul_le_mul_of_nonneg_left : a ≤ b → 0 ≤ c → c * a ≤ c * b`: multiply both sides of `≤` on the left
by a nonnegative factor. `hc.le` turns `hc : 0 < c` into `0 ≤ c`. -/
example (a b c : ℝ) (h : a ≤ b) (hc : 0 < c) (G : Prop) (g : c * a ≤ c * b → G) : G := by
  have k := mul_le_mul_of_nonneg_left h hc.le
  exact g k

/-! ### R12. `rw [div_lt_div_iff₀ hb hd]` · goal: `a / b < c / d` → `a * d < c * b`
`div_lt_div_iff₀ : 0 < b → 0 < d → (a / b < c / d ↔ a * d < c * b)`. -/
example (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) : a / b < c / d := by
  rw [div_lt_div_iff₀ hb hd]
  exact h

/-! ### R13. `have key := mul_lt_mul_of_pos_left h hc` · context gains `key : c * a < c * b`
`mul_lt_mul_of_pos_left : a < b → 0 < c → c * a < c * b`: multiply a strict inequality by a
positive factor, on the left. -/
example (a b c : ℝ) (h : a < b) (hc : 0 < c) (G : Prop) (g : c * a < c * b → G) : G := by
  have key := mul_lt_mul_of_pos_left h hc
  exact g key

/-! ## Sums over `Finset.range` by induction -/

/-! ### R14. `induction n with | zero => ?_ | succ k ih => ?_` · goal list: one goal → two
Case `zero`: `n` becomes `0`. Case `succ`: `n` becomes `k + 1`, and the context gains `ih`, the
statement for `k`. -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) (n : ℕ) : P n := by
  induction n with | zero => ?_ | succ k ih => ?_
  · exact h0
  · exact hs k ih

/-! ### R15. `rw [Finset.sum_range_succ]` · goal: the last term comes out of the sum
`Finset.sum_range_succ : ∑ x ∈ range (n + 1), f x = ∑ x ∈ range n, f x + f n`. -/
example (f : ℕ → ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (∑ x ∈ Finset.range n, f x + f n)) :
    P (∑ x ∈ Finset.range (n + 1), f x) := by
  rw [Finset.sum_range_succ]
  exact h

/-! ### R16. `push_cast` · goal: `↑(n + 1)` → `↑n + 1` (the cast `ℕ → ℝ` pushed to the variable) -/
example (n : ℕ) (P : ℝ → Prop) (h : P ((n : ℝ) + 1)) : P ((n + 1 : ℕ) : ℝ) := by
  push_cast
  exact h

/-! ### R17. `linear_combination h₁ + h₂` · closes `a ≤ b` from `h₁ : l₁ ≤ r₁`, `h₂ : l₂ ≤ r₂`
It adds the two hypotheses and checks with `ring` that what is left, `(a - b) - (l₁ + l₂ - r₁ - r₂)`,
is a constant `≤ 0`. Unlike `linarith`, `ring` handles `x / d` with `d` an unknown. -/
example (a b c d e : ℝ) (h₁ : a / e ≤ b) (h₂ : c / e ≤ d) : (a + c) / e ≤ b + d := by
  linear_combination h₁ + h₂

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A quotient by a `max`, bounded through its right side (R2, R3, R4, R5, R6, R7) -/
example (y a b : ℝ) (hy : 0 < y) (hb : 0 < b) : y / max a (b / 2) ≤ 2 * y / b := by
  calc _ ≤ y / (b / 2) := ?_
    _ = 2 * y / b := ?_
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right _ _)
  · rw [div_div_eq_mul_div]
    rw [mul_comm y 2]

/-! ### W2. A `max` that is its right side, from a cross-multiplied fact (R8, R9, R10) -/
example (x y : ℝ) (h : 3 * x ≤ 2 * y) : perUnit (max (x / 2) (y / 3)) 1 = y / 3 / 1 := by
  have hle : x / 2 ≤ y / 3 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  rw [perUnit, max_eq_right hle]

/-! ### W3. A product bound from a scaled hypothesis (R11, R4, R9) -/
example (x y z : ℝ) (hx : 0 < x) (h : 2 * y ≤ z) : 2 * x * y ≤ z * x + x * x := by
  have k₁ := mul_le_mul_of_nonneg_left h hx.le
  have k₂ : 0 ≤ x * x := by positivity
  linarith

/-! ### W4. `y / (1 + y)` grows with `y` (R9, R12, R4) -/
example (y₁ y₂ : ℝ) (h1 : 0 < y₁) (h : y₁ < y₂) : y₁ / (1 + y₁) < y₂ / (1 + y₂) := by
  have h2 : 0 < y₂ := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-! ### W5. A lower bound on a sum of maxima, by induction (R14, R15, R5, R16, R17) -/
example (d : ℝ) (T : ℕ) :
    ((T : ℝ) * (T - 1) / 2) / d ≤ ∑ t ∈ Finset.range T, max 0 ((t : ℝ) / d) := by
  induction T with | zero => ?_ | succ n ih => ?_
  · simp
  rw [Finset.sum_range_succ]
  have hstep : (n : ℝ) / d ≤ max 0 ((n : ℝ) / d) := le_max_right _ _
  push_cast
  linear_combination ih + hstep

end M319Guide
