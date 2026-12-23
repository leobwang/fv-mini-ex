/- Guide for M389 (A discrete control barrier function keeps a robot off the wall).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. `G` is a
goal that a step leaves alone.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

namespace M389Guide

/-! # Part R · Reference entries -/

/-! ## Induction and powers -/

/-! ### R1. `sub_nonneg` · `0 ≤ a - b ↔ b ≤ a` · goal, or context when used as a term
`sub_nonneg.mpr` goes from `b ≤ a` to `0 ≤ a - b`; `sub_nonneg.mp` goes back. -/
example (a b : ℝ) (h : b ≤ a) : 0 ≤ a - b := by
  rw [sub_nonneg]
  exact h

example (a b : ℝ) (hab : b ≤ a) (G : Prop) (g : 0 ≤ a - b → G) : G := by
  have h := sub_nonneg.mpr hab
  exact g h

/-! ### R2. `induction k with` · goal → a goal for `0` and a goal for `k + 1` with `ih` in context
The entry writes `=> ?_` so that both cases show up as goals. In the exercise, put the tactics right
after each `=>` instead (W1). -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ k, Q k → Q (k + 1)) (k : ℕ) : Q k := by
  induction k with | zero => ?_ | succ k ih => ?_
  · exact h0
  · exact hs k ih

/-! ### R3. `pow_zero`, then `one_mul` · goal: `r ^ 0 * a` → `a` -/
example (r a : ℝ) (P : ℝ → Prop) (h : P a) : P (r ^ 0 * a) := by
  rw [pow_zero]
  rw [one_mul]
  exact h

/-! ### R4. `calc` · goal → one goal per link -/
example (a b c : ℝ) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  refine
    calc a ≤ b := ?_
      _ ≤ c := ?_
  · exact h1
  · exact h2

/-! ### R5. `pow_succ` · goal: `r ^ (n + 1)` → `r ^ n * r` -/
example (r : ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (r ^ n * r)) : P (r ^ (n + 1)) := by
  rw [pow_succ]
  exact h

/-! ### R6. `ring` · closes an equation that is true in every commutative ring -/
example (p r a : ℝ) : p * r * a = r * (p * a) := by
  ring

/-! ### R7. `mul_le_mul_of_nonneg_left` · goal: cancel a nonnegative left factor -/
example (a b c : ℝ) (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact h

/-! ### R8. `pow_nonneg` · context gains `0 ≤ r ^ n` -/
example (r : ℝ) (hr : 0 ≤ r) (n : ℕ) (G : Prop) (g : 0 ≤ r ^ n → G) : G := by
  have h := pow_nonneg hr n
  exact g h

/-! ### R9. `mul_nonneg` · goal → one goal per factor -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  refine mul_nonneg ?_ ?_
  · exact ha
  · exact hb

/-! ### R10. `h1.trans` · goal `a ≤ c` → `b ≤ c`, from `h1 : a ≤ b` -/
example (a b c : ℝ) (h1 : a ≤ b) (h : b ≤ c) : a ≤ c := by
  refine h1.trans ?_
  exact h

/-! ## The capped velocity -/

/-! ### R11. `min_le_right` · context gains `min a b ≤ b` -/
example (a b : ℝ) (G : Prop) (g : min a b ≤ b → G) : G := by
  have h := min_le_right a b
  exact g h

/-! ### R12. `le_div_iff₀` · `0 < c → (a ≤ b / c ↔ a * c ≤ b)` · goal, or context with `at` -/
example (a b c : ℝ) (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  rw [le_div_iff₀ hc]
  exact h

example (a b c : ℝ) (hc : 0 < c) (h : a ≤ b / c) (G : Prop) (g : a * c ≤ b → G) : G := by
  rw [le_div_iff₀ hc] at h
  exact g h

/-! ### R13. `linarith` · closes an inequality that follows linearly from the context
Products such as `v * t` and `r * y` count as single unknowns after multiplying out. -/
example (r y v t : ℝ) (h : v * t ≤ r * y) : (2 - r) * y ≤ 2 * y - v * t := by
  linarith

/-! ## One step of the filtered system -/

/-! ### R14. `rw [f]` for a recursive `f` · goal: `f (k + 1)` → the body of that equation -/
def grow : ℕ → ℝ
  | 0 => 1
  | k + 1 => grow k + 3

example (k : ℕ) (P : ℝ → Prop) (h : P (grow k + 3)) : P (grow (k + 1)) := by
  rw [grow]
  exact h

/-! ### R15. Using a general fact with a chosen function · context
`gen` holds for every `f`. Giving it `fun z => c - z` makes `f a` print as `c - a`. -/
example (a b c : ℝ) (gen : ∀ f : ℝ → ℝ, f a ≤ f b) (G : Prop) (g : c - a ≤ c - b → G) : G := by
  have h := gen (fun z => c - z)
  exact g h

/-! ## Minimum and absolute value -/

/-! ### R16. `unfold f` · goal: a defined name → its body -/
def lower (a b : ℝ) : ℝ := a - 2 * b

example (a b : ℝ) (P : ℝ → Prop) (h : P (a - 2 * b)) : P (lower a b) := by
  unfold lower
  exact h

/-! ### R17. `min_eq_left`, `min_eq_right` · goal: `min a b` → the smaller argument -/
example (a b : ℝ) (hab : a ≤ b) (P : ℝ → Prop) (h : P a) : P (min a b) := by
  rw [min_eq_left hab]
  exact h

example (a b : ℝ) (hba : b ≤ a) (P : ℝ → Prop) (h : P b) : P (min a b) := by
  rw [min_eq_right hba]
  exact h

/-! ### R18. `rcases le_total a b with h | h` · one goal → two, each with one order in context -/
example (a b : ℝ) (G : Prop) (g1 : a ≤ b → G) (g2 : b ≤ a → G) : G := by
  rcases le_total a b with h | h
  · exact g1 h
  · exact g2 h

/-! ### R19. `sub_self`, `abs_zero`, then `abs_nonneg` · goal: `|a - a|` → `0`, and `0 ≤ |x|` closes -/
example (a x : ℝ) : |a - a| ≤ |x| := by
  rw [sub_self]
  rw [abs_zero]
  exact abs_nonneg x

/-! ### R20. `abs_of_nonpos` · `a ≤ 0 → |a| = -a` · goal
Write `rw [abs_of_nonpos (by linarith)]` when `a ≤ 0` follows from the context. -/
example (a : ℝ) (ha : a ≤ 0) (P : ℝ → Prop) (h : P (-a)) : P |a| := by
  rw [abs_of_nonpos ha]
  exact h

/-! # Part W · Worked combinations -/

/-! ### W1. Induction with a `calc` step (R2–R7): powers of a number in `[0, 1]` stay below 1 -/
example (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) : a ^ n ≤ 1 := by
  induction n with
  | zero => rw [pow_zero]
  | succ n ih =>
    calc a ^ (n + 1) = a * a ^ n := by rw [pow_succ]; ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left ih ha
      _ ≤ 1 := by rw [mul_one]; exact ha1

/-! ### W2. A bound with a division, used through its product form (R11, R12, R13)
A pump delivers at most `c / t` per second, so in `t` seconds the tank level `y` rises by at most `c`. -/
example (y q c t : ℝ) (ht : 0 < t) : y + min q (c / t) * t ≤ y + c := by
  have h := min_le_right q (c / t)
  rw [le_div_iff₀ ht] at h
  linarith

/-! ### W3. A `min` inside an absolute value (R18, R17, R19) -/
example (a : ℝ) : |min a 0| ≤ |a| := by
  rcases le_total a 0 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    rw [abs_zero]
    exact abs_nonneg a

/-! ### W4. Two absolute values with known signs (R20 twice, R13) -/
example (a b : ℝ) (hb : b ≤ a) (ha : a ≤ 3) : |a - 3| ≤ |b - 3| := by
  rw [abs_of_nonpos (by linarith)]
  rw [abs_of_nonpos (by linarith)]
  linarith

end M389Guide
