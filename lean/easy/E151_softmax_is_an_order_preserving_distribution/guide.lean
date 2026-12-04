/- Guide for E151 (Softmax is an order-preserving probability vector).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a normalised score vector, a
softmax with an extra zero logit).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

open Finset Real

namespace E151Guide

/-! # Part R · Reference entries -/

/-! ## Seeing the quotient -/

/-- `nrm f` rescales a vector of scores so that its entries sum to `1` (when the total is not `0`). -/
noncomputable def nrm {ι : Type} [Fintype ι] (f : ι → ℝ) : ι → ℝ :=
  fun i => f i / ∑ j, f j

/-! ### R1. `unfold nrm` · goal: the name `nrm` → its body, also under a `∑`
`unfold` rewrites every occurrence, inside binders too, and applies the `fun` to its argument. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (P : ℝ → Prop) (h : P (∑ i, f i / ∑ j, f j)) :
    P (∑ i, nrm f i) := by
  unfold nrm
  exact h

/-! ## Signs -/

/-! ### R2. `positivity` · closes `0 < e` (or `0 ≤ e`) when `e` is built from positive pieces
It knows `exp t > 0`, that a sum of positive terms over a NONEMPTY index type (`Fin (n + 1)`) is
`> 0`, that a quotient of positives is `> 0`, and it uses hypotheses `0 < c` about variables. -/
example {n : ℕ} (y : Fin (n + 1) → ℝ) : 0 < ∑ j, exp (y j) := by
  positivity

example {n : ℕ} (a : ℝ) (y : Fin (n + 1) → ℝ) : 0 < exp a / ∑ j, exp (y j) := by
  positivity

/-- Over `Fin n` the sum may be empty (`n = 0`), so `positivity` proves only `0 ≤`. -/
example {n : ℕ} (y : Fin n → ℝ) : 0 ≤ ∑ j, exp (y j) := by
  positivity

/-! ## Summing quotients -/

/-! ### R3. `rw [← Finset.sum_div]` · goal: `∑ i, f i / c` → `(∑ i, f i) / c`
`Finset.sum_div : (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a`; `←` uses it right to left, pulling the
common denominator out of the sum. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (P : ℝ → Prop) (h : P ((∑ i, f i) / c)) :
    P (∑ i, f i / c) := by
  rw [← Finset.sum_div]
  exact h

/-! ### R4. `have h := ha.ne'` · context gains `h : a ≠ 0` from `ha : 0 < a`
`LT.lt.ne' : b < a → a ≠ b`. Dot notation: `ha.ne'` applies it to `ha`. (`ha.ne` gives `0 ≠ a`.) -/
example (a : ℝ) (ha : 0 < a) (G : Prop) (g : a ≠ 0 → G) : G := by
  have h := ha.ne'
  exact g h

/-! ### R5. `rw [div_self h]` · goal: `a / a` → `1`, given `h : a ≠ 0`
`div_self : a ≠ 0 → a / a = 1`. If the goal becomes `1 = 1`, `rw` closes it by itself. -/
example (a : ℝ) (h : a ≠ 0) (P : ℝ → Prop) (hP : P 1) : P (a / a) := by
  rw [div_self h]
  exact hP

/-! ## Comparing quotients -/

/-! ### R6. `gcongr` · goal `exp a / c ≤ exp b / c` → `a ≤ b`
`gcongr` ("generalized congruence") compares two sides with the same shape: it peels the common
`/ c` (side goal `0 ≤ c`, proved by `positivity` from `hc`) and then `exp` (it is monotone), and
leaves what differs. A hypothesis `a ≤ b` (or `a < b`) in the context closes that goal at once. -/
example (a b c : ℝ) (hc : 0 < c) (hab : 0 ≤ b - a) : exp a / c ≤ exp b / c := by
  gcongr
  linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Scores with a positive total, once normalised, sum to `1`: R1, R3, R4, R5 -/
example {n : ℕ} (f : Fin (n + 1) → ℝ) (hS : 0 < ∑ j, f j) : ∑ i, nrm f i = 1 := by
  unfold nrm
  rw [← Finset.sum_div]
  rw [div_self hS.ne']

/-! ### W2. The total of squares plus one is positive, so W1 applies to it: R2 -/
example {n : ℕ} (y : Fin (n + 1) → ℝ) : 0 < ∑ j, (y j ^ 2 + 1) := by
  positivity

/-! ### W3. A softmax with an extra zero logit (denominator `1 + ∑ j, exp (y j)`) keeps order: R6 -/
example {n : ℕ} (y : Fin n → ℝ) (i k : Fin n) (h : y i ≤ y k) :
    exp (y i) / (1 + ∑ j, exp (y j)) ≤ exp (y k) / (1 + ∑ j, exp (y j)) := by
  gcongr

end E151Guide
