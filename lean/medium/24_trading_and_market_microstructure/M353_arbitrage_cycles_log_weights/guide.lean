/- Guide for M353 (Arbitrage cycles, -log weights and consistent prices).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use `induction l … with | nil => ?_ | cons x xs ih => ?_` so that both cases show up as
goals in the infoview; in a proof you put the tactics right after each `=>`.
The guide's own objects, which are NOT the exercise's:
  `climb`    the total height climbed on a hike from hill `i` through the hills of a list;
  `growth`   an account's growth factor over a list of periods, and `logGrowth` its log-return;
  a two-currency round trip (Part W).
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), `List`, and E180 (`Real.log_mul`, `Real.log_pos_iff`).
-/
import Mathlib

namespace M353Guide

/-- Height climbed on a hike that starts at hill `i` and visits the hills of the list in order
(a descent counts negative). -/
def climb (h : ℕ → ℤ) : ℕ → List ℕ → ℤ
  | _, [] => 0
  | i, j :: js => (h j - h i) + climb h j js

/-- Growth factor of an account over the periods `ts`; period `t` multiplies it by `g t`. -/
def growth (g : ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | t :: ts => g t * growth g ts

/-- The log-returns of the periods, added up. -/
noncomputable def logGrowth (g : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | t :: ts => Real.log (g t) + logGrowth g ts

/-! # Part R · Reference entries -/

/-! ## Induction along a walk -/

/-! ### R1. `induction l generalizing i with | nil => ?_ | cons x xs ih => ?_` · goal list, context
A walk `i → x :: xs` continues as the walk `x → xs`: a NEW start. Plain `induction l` keeps `i`
fixed, so `ih` would speak about the walk from `i` only. `generalizing i` makes the induction
hypothesis `ih : ∀ (i : α), P i xs`, usable at the new start `x`. -/
example {α : Type} (P : α → List α → Prop) (h0 : ∀ i, P i [])
    (h1 : ∀ x xs, (∀ i, P i xs) → ∀ i, P i (x :: xs)) (l : List α) (i : α) : P i l := by
  induction l generalizing i with | nil => ?_ | cons x xs ih => ?_
  · exact h0 i
  · exact h1 x xs ih i

/-! ### R2. `simp only [f]` · goal: one clause of a recursive definition unfolded
`f` is defined by cases on the list, so `simp only [f]` rewrites `f i []` and `f i (j :: js)` with
the matching clause. It unfolds only when the list is literally `[]` or `_ :: _`. -/
example (h : ℕ → ℤ) (i j : ℕ) (js : List ℕ) (P : ℤ → Prop) (hp : P (h j - h i + climb h j js)) :
    P (climb h i (j :: js)) := by
  simp only [climb]
  exact hp

/-! ### R3. `simp [f]` · closes a `nil` case: unfolds `f` at `[]`, then numerals
`simp` also knows `Real.log_one : Real.log 1 = 0` and `neg_zero : -0 = 0`. -/
example (g : ℕ → ℝ) : 0 < growth g [] := by
  simp [growth]

example (g : ℕ → ℝ) : logGrowth g [] = Real.log (growth g []) := by
  simp [logGrowth, growth]

/-! ### R4. `mul_pos` · `0 < a → 0 < b → 0 < a * b` · closes the goal `0 < a * b` -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  exact mul_pos ha hb

/-! ## Logs -/

/-! ### R5. `rw [Real.log_mul hx hy]` · goal: `Real.log (x * y)` → `Real.log x + Real.log y`
The lemma is `Real.log_mul : x ≠ 0 → y ≠ 0 → Real.log (x * y) = Real.log x + Real.log y`. -/
example (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (P : ℝ → Prop) (h : P (Real.log x + Real.log y)) :
    P (Real.log (x * y)) := by
  rw [Real.log_mul hx hy]
  exact h

/-! ### R6. `hx.ne'` · from `hx : 0 < x`, the proof of `x ≠ 0` (lemma `LT.lt.ne'`)
Works on any term proving `0 < x`, such as `(hf a).ne'` for `hf : ∀ a, 0 < f a`. -/
example (f : ℕ → ℝ) (hf : ∀ a, 0 < f a) (a : ℕ) : f a ≠ 0 := by
  exact (hf a).ne'

/-! ### R7. `rw [neg_lt_zero]` · goal: `-x < 0` → `0 < x` (`neg_lt_zero : -a < 0 ↔ 0 < a`) -/
example (x : ℝ) (Q : Prop) (h : Q ↔ 0 < x) : Q ↔ -x < 0 := by
  rw [neg_lt_zero]
  exact h

/-! ### R8. `rw [Real.log_pos_iff hx]` · goal: `0 < Real.log x` → `1 < x`
The lemma is `Real.log_pos_iff : 0 ≤ x → (0 < Real.log x ↔ 1 < x)`. When the rewrite makes both
sides of an `↔` the same, `rw` closes the goal by itself. -/
example (x : ℝ) (hx : 0 ≤ x) : 1 < x ↔ 0 < Real.log x := by
  rw [Real.log_pos_iff hx]

/-! ### R9. `hx.le` · from `hx : 0 < x`, the proof of `0 ≤ x` (lemma `LT.lt.le`) -/
example (f : ℕ → ℝ) (hf : ∀ a, 0 < f a) (a : ℕ) : 0 ≤ f a := by
  exact (hf a).le

/-! ## A walk with a fixed last step -/

/-! ### R10. `List.nil_append`, `List.cons_append` · goal: `l ++ [k]` brought to `[]`/`_ :: _` form
`List.nil_append : [] ++ ys = ys` and `List.cons_append : x :: xs ++ ys = x :: (xs ++ ys)`. After
them a recursive definition can unfold (R2). -/
example {α : Type} (x k : α) (xs : List α) (P : List α → Prop) (h : P (x :: (xs ++ [k]))) :
    P (x :: xs ++ [k]) := by
  simp only [List.cons_append]
  exact h

example {α : Type} (k : α) (P : List α → Prop) (h : P [k]) : P ([] ++ [k]) := by
  simp only [List.nil_append]
  exact h

/-! ### R11. `mul_one` · goal: `a * 1` → `a` -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (a * b)) : P (a * 1 * b) := by
  simp only [mul_one]
  exact h

/-! ## Inequalities with products -/

/-! ### R12. `mul_le_mul_of_nonneg_left` · `b ≤ c → 0 ≤ a → a * b ≤ a * c`
Multiplies both sides of an inequality by a nonnegative factor on the left. Used as a term. -/
example (a b c : ℝ) (hbc : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := by
  exact mul_le_mul_of_nonneg_left hbc ha

/-! ### R13. `linarith` with products · a product of atoms is one unknown, up to order and brackets
`linarith` multiplies out and sorts each product, so `a * (b * c)` and `a * b * c` are the same
monomial. It never multiplies two hypotheses together: give the products it needs as facts. -/
example (a b c d e : ℝ) (h1 : a * (b * c) ≤ a * d) (h2 : a * d ≤ e) : a * b * c ≤ e := by
  linarith

/-! ### R14. `mul_le_iff_le_one_left` · `0 < b → (a * b ≤ b ↔ a ≤ 1)` · cancel a positive factor
`(mul_le_iff_le_one_left hb).mp h` turns `h : a * b ≤ b` into `a ≤ 1`. -/
example (a b : ℝ) (hb : 0 < b) (h : a * b ≤ b) : a ≤ 1 := by
  exact (mul_le_iff_le_one_left hb).mp h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A product along a list and its log, through a `have` over every list: R1 (here no start
varies, so no `generalizing`), R3, R2, R4; then R2, `rw [ih]`, R5 with R6. -/
example (g : ℕ → ℝ) (hg : ∀ t, 0 < g t) (ts : List ℕ) :
    logGrowth g ts = Real.log (growth g ts) := by
  have hpos : ∀ l : List ℕ, 0 < growth g l := by
    intro l
    induction l with | nil => ?_ | cons t l ih => ?_
    · simp [growth]
    · simp only [growth]
      exact mul_pos (hg t) ih
  induction ts with | nil => ?_ | cons t ts ih => ?_
  · simp [logGrowth, growth]
  simp only [logGrowth, growth]
  rw [ih, Real.log_mul (hg t).ne' (hpos ts).ne']

/-! ### W2. A hike that ends at a fixed hill `k`: R1 with `generalizing i`, R10 before R2, then
`rw [ih]` at the new start and `ring`. The total climb telescopes to `h k - h i`. -/
example (h : ℕ → ℤ) (k : ℕ) (js : List ℕ) (i : ℕ) : climb h i (js ++ [k]) = h k - h i := by
  induction js generalizing i with | nil => ?_ | cons j js ih => ?_
  · simp only [List.nil_append, climb]
    ring
  simp only [List.cons_append, climb]
  rw [ih j]
  ring

/-! ### W3. A two-currency round trip A → B → A with rates `x` (B per A) and `y` (A per B), and
consistent prices `pA`, `pB`: R12 with R9, R13, R14. -/
example (x y pA pB : ℝ) (hx : 0 < x) (hpA : 0 < pA) (hAB : x * pB ≤ pA) (hBA : y * pA ≤ pB) :
    x * y ≤ 1 := by
  have h1 : x * (y * pA) ≤ x * pB := mul_le_mul_of_nonneg_left hBA hx.le
  have h2 : x * y * pA ≤ pA := by linarith
  exact (mul_le_iff_le_one_left hpA).mp h2

end M353Guide
