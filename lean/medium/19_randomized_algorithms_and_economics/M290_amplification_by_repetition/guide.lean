/- Guide for M290 (Amplifying a one-sided Monte Carlo test).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`ENNReal` is the type written `ℝ≥0∞` on paper: the real numbers ≥ 0, with ∞.
Part W: worked combinations on objects that are NOT the exercise's (a coin that picks between the output 5
and a draw from `q`; the fraction `left`).
Assumed: Lean basics.
-/
import Mathlib

namespace M290Guide

/-! # Part R · Reference entries -/

/-! ## Induction and recursive definitions -/

/-! ### R1. `induction k with` · goal → two goals; the second one gains `k` and `ih` -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) (k : ℕ) : P k := by
  induction k with
  | zero => exact h0
  | succ k ih => exact hs k ih

-- With `?_` after each `=>`, both cases stay open and the infoview shows the two goals together:
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) (k : ℕ) : P k := by
  induction k with | zero => ?_ | succ k ih => ?_
  · exact h0
  · exact hs k ih

/-! ### R2. `rw [f]` for a recursive `f` · goal: `f 0` or `f (k + 1)` → the matching line of `f`
`left a k` is what is left of 1 after keeping the fraction `a` of it `k` times. -/
noncomputable def left (a : ENNReal) : ℕ → ENNReal
  | 0 => 1
  | k + 1 => a * left a k

example (a : ENNReal) (P : ENNReal → Prop) (h : P 1) : P (left a 0) := by
  rw [left]
  exact h

example (a : ENNReal) (k : ℕ) (P : ENNReal → Prop) (h : P (a * left a k)) : P (left a (k + 1)) := by
  rw [left]
  exact h

/-! ## Probabilities -/

/-! ### R3. `PMF.pure_apply` · goal: a probability under `PMF.pure a` → an `if` -/
-- `open Classical in` is only needed to write `if b = a` for an arbitrary type `α`: it lets Lean decide any
-- statement, which is also how the lemma does it. You do not need it in the exercise.
open Classical in
example {α : Type} (a b : α) (P : ENNReal → Prop) (h : P (if b = a then 1 else 0)) :
    P (PMF.pure a b) := by
  rw [PMF.pure_apply]
  exact h

/-! ### R4. `if_pos`, `if_neg` · goal: an `if` → its first or its second branch -/
example {α : Type} (x y : α) (P : α → Prop) (h : P x) : P (if true = true then x else y) := by
  rw [if_pos rfl]
  exact h

example {α : Type} (x y : α) (P : α → Prop) (h : P y) : P (if false = true then x else y) := by
  rw [if_neg Bool.false_ne_true]
  exact h

example {α : Type} (x y : α) (P : α → Prop) (h : P y) : P (if true = false then x else y) := by
  rw [if_neg (by decide)]
  exact h

/-! ### R5. `pow_zero` · goal: `a ^ 0` → `1` -/
example (a : ENNReal) (P : ENNReal → Prop) (h : P 1) : P (a ^ 0) := by
  rw [pow_zero]
  exact h

/-! ### R6. `PMF.bind_apply` · goal: a probability under `bind` → a sum over the first draw -/
example {α β : Type} (p : PMF α) (f : α → PMF β) (b : β) (P : ENNReal → Prop)
    (h : P (∑' a, p a * f a b)) : P (p.bind f b) := by
  rw [PMF.bind_apply]
  exact h

/-! ### R7. `tsum_bool` · goal: a sum over `Bool` → two terms, `false` first -/
example (g : Bool → ENNReal) (P : ENNReal → Prop) (h : P (g false + g true)) : P (∑' b, g b) := by
  rw [tsum_bool]
  exact h

/-! ## Arithmetic in `ENNReal` -/

/-! ### R8. `mul_zero`, `zero_mul`, `add_zero` · goal: a term with a factor 0 disappears -/
example (a b : ENNReal) (P : ENNReal → Prop) (h : P a) : P (a + b * 0) := by
  rw [mul_zero]
  rw [add_zero]
  exact h

example (b : ENNReal) (P : ENNReal → Prop) (h : P 0) : P (0 * b) := by
  rw [zero_mul]
  exact h

/-! ### R9. `rw [ih]` · goal: the left side of the induction hypothesis → its right side -/
example (a : ENNReal) (f : ℕ → ENNReal) (k : ℕ) (ih : f k = a ^ k) (P : ENNReal → Prop)
    (h : P (a * a ^ k)) : P (a * f k) := by
  rw [ih]
  exact h

/-! ### R10. `pow_succ'` · goal: `a ^ (k + 1)` → `a * a ^ k`, the new factor on the left -/
example (a : ENNReal) (k : ℕ) (P : ENNReal → Prop) (h : P (a * a ^ k)) : P (a ^ (k + 1)) := by
  rw [pow_succ']
  exact h

/-! ## Inequalities -/

/-! ### R11. `rw [thm]` with a theorem you proved before · goal: its left side → its right side -/
example (f g : ℕ → ENNReal) (thm : ∀ n, f n = g n) (k : ℕ) (c : ENNReal) (h : g k ≤ c) : f k ≤ c := by
  rw [thm]
  exact h

/-! ### R12. `gcongr` · goal: `a ^ k ≤ b ^ k` → `a ≤ b`, closed at once if it is a hypothesis -/
example (a b c : ENNReal) (h1 : a ≤ c) (h2 : c ≤ b) (k : ℕ) : a ^ k ≤ b ^ k := by
  gcongr
  exact h1.trans h2

example (a b : ENNReal) (h : a ≤ b) (k : ℕ) : a ^ k ≤ b ^ k := by
  gcongr

/-! ### R13. `ENNReal.pow_le_pow_left` · the same step as a lemma: `a ≤ b → a ^ n ≤ b ^ n` -/
example (a b : ENNReal) (h : a ≤ b) (k : ℕ) : a ^ k ≤ b ^ k := by
  exact ENNReal.pow_le_pow_left h

/-! ### R14. `simp [h1, h2]` · closes a goal that is only `if`s and zeros, given the facts it needs -/
example (a b x y : ENNReal) (h1 : x = 0) (h2 : b = 0) :
    a * (if false = true then y else x) + b * y = 0 := by
  simp [h1, h2]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. One draw, then an `if`: R6, R7, R4, R3, R4, R8
`coin` is any coin. Flip it; on heads (`true`) output 5, on tails draw the output from `q`. -/
example (coin : PMF Bool) (q : PMF ℕ) :
    (coin.bind fun b => if b then PMF.pure 5 else q) 7 = coin false * q 7 := by
  rw [PMF.bind_apply]
  rw [tsum_bool]
  rw [if_neg Bool.false_ne_true]
  rw [if_pos rfl]
  rw [PMF.pure_apply]
  rw [if_neg (by decide)]
  rw [mul_zero]
  rw [add_zero]

/-! ### W2. The same with `simp` after R7 -/
example (coin : PMF Bool) (q : PMF ℕ) :
    (coin.bind fun b => if b then PMF.pure 5 else q) 7 = coin false * q 7 := by
  rw [PMF.bind_apply, tsum_bool]
  simp

/-! ### W3. A recursive function is a power: R1, R2, R5, R9, R10 -/
theorem left_eq (a : ENNReal) (k : ℕ) : left a k = a ^ k := by
  induction k with
  | zero =>
    rw [left]
    rw [pow_zero]
  | succ k ih =>
    rw [left]
    rw [ih]
    rw [pow_succ']

-- The case `succ` on its own, one state after each step:
example (a : ENNReal) (k : ℕ) (ih : left a k = a ^ k) : left a (k + 1) = a ^ (k + 1) := by
  rw [left]
  rw [ih]
  rw [pow_succ']

/-! ### W4. An exact value gives a bound: R11, R12 -/
example (a : ENNReal) (h : a ≤ 1 / 3) (k : ℕ) : left a k ≤ (1 / 3) ^ k := by
  rw [left_eq]
  gcongr

end M290Guide
