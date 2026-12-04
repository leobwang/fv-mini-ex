/- Guide for M273 (LayerNorm: shift and scale invariance, zero mean, unit variance).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (half a sum instead of a mean,
a shift by 2, a scale by 3 or 2, a division by 2 or 3 in place of a square root).
Assumed: Lean basics (E001–E033), M263 (`unfold`, `Finset.sum_div`, `(fun i => …) j` after `unfold`);
`positivity` is R16 and `field_simp` is R4.
-/
import Mathlib

open Finset Real

namespace M273Guide

/-! # Part R · Reference entries -/

/-- `half y` is half the total of the entries of `y`: a number computed from a vector. -/
noncomputable def half {m : ℕ} (y : Fin (m + 1) → ℝ) : ℝ := (∑ j, y j) / 2

/-- `dev y` subtracts `half y` from every entry: a vector computed from a vector. -/
noncomputable def dev {m : ℕ} (y : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ := fun i => y i - half y

/-! ## Sums of shifted vectors -/

/-! ### R1. `unfold half` · goal: the name → its body; an argument `fun …` stays unapplied
The argument `fun j => f j + c` is put in for `y`, so the body shows `(fun j => f j + c) j`, which
means `f j + c`. R2, R5, R7 and R9 see through it (each entry shows that). -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) (c : ℝ) (P : ℝ → Prop)
    (h : P ((∑ j, (fun j => f j + c) j) / 2)) : P (half (fun j => f j + c)) := by
  unfold half
  exact h

/-! ### R2. `rw [Finset.sum_add_distrib]` · goal: a sum of `a + b` terms → two sums
`Finset.sum_add_distrib : ∑ i ∈ s, (f i + g i) = ∑ i ∈ s, f i + ∑ i ∈ s, g i`. The left side
matches `∑ j, (fun j => f j + c) j` as it stands: no `simp only` step first. -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) (c : ℝ) (P : ℝ → Prop)
    (h : P (∑ x, f x + ∑ _x : Fin (m + 1), c)) : P (∑ j, (fun j => f j + c) j) := by
  rw [Finset.sum_add_distrib]
  exact h

/-! ### R3. `simp` · goal: a sum of a constant `c` over `Fin (m + 1)` → `(↑m + 1) * c`
`simp` counts the terms (`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`), turns `•` into
`*` and moves the cast. The count comes first. -/
example {m : ℕ} (c : ℝ) (P : ℝ → Prop) (h : P ((↑m + 1) * c)) : P (∑ _j : Fin (m + 1), c) := by
  simp
  exact h

/-! ### R4. `field_simp` · goal: clear the denominators, then simplify
It multiplies out every denominator it can show is nonzero (here `↑m + 1`, which it proves by
itself), then tidies the result. It closes the goal when both sides agree (W1), or leaves an
equation without fractions, as below, which `ring` finishes. -/
example {m : ℕ} (S : ℝ) (h : S * (1 - 1) = 0) : S - (↑m + 1) * (S / (↑m + 1)) = 0 := by
  field_simp
  exact h

/-! ### R5. `simp only [add_sub_add_right_eq_sub]` · goal: `(a + c) - (b + c)` → `a - b`
`add_sub_add_right_eq_sub : a + c - (b + c) = a - b`. `simp only` also applies the leftover
`(fun j => …) i` to `i` first, so the shifted entry below is matched. -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) (b c : ℝ) (i : Fin (m + 1)) (P : ℝ → Prop)
    (h : P (f i - b)) : P ((fun j => f j + c) i - (b + c)) := by
  simp only [add_sub_add_right_eq_sub]
  exact h

/-! ### R6. `unfold dev` · goal: a vector-valued name → its body at index `i`
`half` inside the body is a different name, so it stays folded: unfold it separately, or rewrite
it with a fact about `half`. -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) (c : ℝ) (i : Fin (m + 1)) (P : ℝ → Prop)
    (h : P ((fun j => f j + c) i - half fun j => f j + c)) : P (dev (fun j => f j + c) i) := by
  unfold dev
  exact h

/-! ## Scaling: common factors and square roots -/

/-! ### R7. `rw [← Finset.mul_sum]` · goal: `∑ i, a * f i` → `a * ∑ i, f i`
`Finset.mul_sum : a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i`; `←` uses it right to left, pulling the
common factor out. It matches `∑ i, (fun j => a * f j) i` as it stands. -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) (a : ℝ) (P : ℝ → Prop)
    (h : P (a * ∑ i, f i)) : P (∑ i, (fun j => a * f j) i) := by
  rw [← Finset.mul_sum]
  exact h

/-! ### R8. `rw [mul_div_assoc]` · goal: `a * b / c` → `a * (b / c)`
`mul_div_assoc : a * b / c = a * (b / c)`. When the two sides become the same, `rw` closes the
goal by itself. -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a * (b / c))) : P (a * b / c) := by
  rw [mul_div_assoc]
  exact h

/-! ### R9. `simp only [← mul_sub, mul_pow]` · goal: `(a * u - a * v) ^ 2` → `a ^ 2 * (u - v) ^ 2`,
under `∑` too
`mul_sub : a * (b - c) = a * b - a * c` (used right to left) and `mul_pow : (a * b) ^ n = a ^ n * b ^ n`.
`rw [← mul_sub]` fails here: the difference sits under the binder `∑ i`, where `rw` cannot reach. -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) (a b : ℝ) (P : ℝ → Prop)
    (h : P (∑ x, a ^ 2 * (f x - b) ^ 2)) : P (∑ i, ((fun j => a * f j) i - a * b) ^ 2) := by
  simp only [← mul_sub, mul_pow]
  exact h

/-! ### R10. `rw [Real.sqrt_mul hx]` · goal: `√(x * y)` → `√x * √y`, given `hx : 0 ≤ x`
`Real.sqrt_mul : 0 ≤ x → ∀ y, √(x * y) = √x * √y`. Only the left factor needs `0 ≤`; for
`x = a ^ 2` pass `(sq_nonneg a)`. -/
example (x y : ℝ) (hx : 0 ≤ x) (P : ℝ → Prop) (h : P (√x * √y)) : P (√(x * y)) := by
  rw [Real.sqrt_mul hx]
  exact h

/-! ### R11. `rw [Real.sqrt_sq ha]` · goal: `√(a ^ 2)` → `a`, given `ha : 0 ≤ a`
`Real.sqrt_sq : 0 ≤ a → √(a ^ 2) = a`. From `ha : 0 < a`, `ha.le : 0 ≤ a`. -/
example (a : ℝ) (ha : 0 ≤ a) (P : ℝ → Prop) (h : P a) : P (√(a ^ 2)) := by
  rw [Real.sqrt_sq ha]
  exact h

/-! ### R12. `rw [mul_div_mul_left b c ha]` · goal: `a * b / (a * c)` → `b / c`, given `ha : a ≠ 0`
`mul_div_mul_left : a ≠ 0 → a * b / (a * c) = b / c`. From `ha : 0 < a`, `ha.ne' : a ≠ 0`; write
`mul_div_mul_left _ _ ha.ne'` and let Lean find `b` and `c`. -/
example (a b c : ℝ) (ha : a ≠ 0) (P : ℝ → Prop) (h : P (b / c)) : P (a * b / (a * c)) := by
  rw [mul_div_mul_left b c ha]
  exact h

/-! ## Centred sums -/

/-! ### R13. `rw [Finset.sum_sub_distrib]` · goal: a sum of `a - b` terms → a difference of sums
`Finset.sum_sub_distrib : ∑ i ∈ s, (f i - g i) = ∑ i ∈ s, f i - ∑ i ∈ s, g i`. -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) (c : ℝ) (P : ℝ → Prop)
    (h : P (∑ x, f x - ∑ _x : Fin (m + 1), c)) : P (∑ i, (f i - c)) := by
  rw [Finset.sum_sub_distrib]
  exact h

/-! ### R14. `rw [← Finset.sum_div]` · goal: `∑ i, f i / c` → `(∑ i, f i) / c`
`Finset.sum_div : (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a`; `←` uses it right to left. -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) (c : ℝ) (P : ℝ → Prop) (h : P ((∑ i, f i) / c)) :
    P (∑ i, f i / c) := by
  rw [← Finset.sum_div]
  exact h

/-! ### R15. `rw [zero_div]` · goal: `0 / a` → `0`
`zero_div a : 0 / a = 0`. In `(0 / 3) / 2` only `0 / 3` matches at first. The first `zero_div`
makes it `0 / 2`, and a `rw` never looks again at what its own rewrite produced, so a second
`zero_div` is needed. -/
example (P : ℝ → Prop) (h : P 0) : P (0 / 3 / 2) := by
  rw [zero_div, zero_div]
  exact h

/-! ## Variance-style goals -/

/-! ### R16. `positivity` · closes `0 ≤ e` when `e` is built from nonnegative pieces
It knows squares are `≥ 0`, sums of nonnegatives are `≥ 0` and `↑m + 1 > 0`. It does not unfold
definitions: on `0 ≤ half …` it fails until `unfold half`. -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) (c : ℝ) : 0 ≤ (∑ j, (f j - c) ^ 2) / (↑m + 1) := by
  positivity

/-! ### R17. `simp only [sub_zero, add_zero, div_pow]` · goal: drop `- 0` and `+ 0`, and
`(a / b) ^ n` → `a ^ n / b ^ n`, under `∑` too
`sub_zero : a - 0 = a`, `add_zero : a + 0 = a`, `div_pow : (a / b) ^ n = a ^ n / b ^ n`. -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) (c s : ℝ) (P : ℝ → Prop)
    (h : P (∑ x, (f x - c) ^ 2 / √s ^ 2)) : P (∑ j, ((f j - c) / √(s + 0) - 0) ^ 2) := by
  simp only [sub_zero, add_zero, div_pow]
  exact h

/-! ### R18. `rw [Real.sq_sqrt hs]` · goal: `√s ^ 2` → `s`, given `hs : 0 ≤ s`
`Real.sq_sqrt : 0 ≤ a → √a ^ 2 = a`. Lean's `√s` is `0` for negative `s`, so `hs` is needed. -/
example (s : ℝ) (hs : 0 ≤ s) (P : ℝ → Prop) (h : P s) : P (√s ^ 2) := by
  rw [Real.sq_sqrt hs]
  exact h

/-! ### R19. `rw [div_right_comm]` · goal: `a / b / c` → `a / c / b`
`div_right_comm : a / b / c = a / c / b`: swap the two divisors. -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a / c / b)) : P (a / b / c) := by
  rw [div_right_comm]
  exact h

/-! ### R20. `rw [← half]` · goal: a definition's body → its name (fold it back)
`rw [half]` uses the equation `half y = (∑ j, y j) / 2`; with `←` it turns a copy of the body back
into `half y`, so a fact about `half y` can be used. -/
example {m : ℕ} (y : Fin (m + 1) → ℝ) (P : ℝ → Prop) (h : P (half y)) : P ((∑ j, y j) / 2) := by
  rw [← half]
  exact h

/-! ### R21. `rw [div_self h]` · goal: `a / a` → `1`, given `h : a ≠ 0`
`div_self : a ≠ 0 → a / a = 1`. Lean's `a / 0 = 0`, so `h` is needed. `rw` needs `a / a` written
out: a body that only unfolds to `a / a` is not found (fold it first, R20). -/
example (a : ℝ) (h : a ≠ 0) (P : ℝ → Prop) (hP : P 1) : P (a / a) := by
  rw [div_self h]
  exact hP

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Shift every entry by 2: `half` grows by `m + 1`. R1, R2, R3, then R4 closes it -/
example {m : ℕ} (y : Fin (m + 1) → ℝ) : half (fun j => y j + 2) = half y + (↑m + 1) := by
  unfold half
  rw [Finset.sum_add_distrib]
  simp
  field_simp

/-! ### W2. Scale every entry by 3: `half` scales by 3. R1, R7, then R8 closes it -/
example {m : ℕ} (y : Fin (m + 1) → ℝ) : half (fun j => 3 * y j) = 3 * half y := by
  unfold half
  rw [← Finset.mul_sum]
  rw [mul_div_assoc]

/-! ### W3. A factor 2 cancels through a square root: R10, R11, R9, then R12 closes it -/
example (u v s : ℝ) : (2 * u - 2 * v) / √(2 ^ 2 * s) = (u - v) / √s := by
  rw [Real.sqrt_mul (sq_nonneg 2)]
  rw [Real.sqrt_sq (by norm_num)]
  simp only [← mul_sub]
  rw [mul_div_mul_left _ _ (by norm_num)]

/-! ### W4. A sum that is `0`, divided twice: R14, then `rw [hs]` and R15 close it -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) (hs : ∑ j, f j = 0) : (∑ j, f j / 2) / 3 = 0 := by
  rw [← Finset.sum_div]
  rw [hs, zero_div, zero_div]

/-! ### W5. Divide every entry by `√s`, where `s` is half the sum of squares (as the variance is a
mean of squares), and take half the sum of squares again: R17, R18, R14, R19, R20, and R21, after
which `rw` closes `1 = 1` -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) (hs : half (fun j => f j ^ 2) ≠ 0)
    (h0 : 0 ≤ half (fun j => f j ^ 2)) :
    (∑ j, (f j / √(half (fun j => f j ^ 2) + 0) - 0) ^ 2) / 2 = 1 := by
  simp only [sub_zero, add_zero, div_pow]
  rw [Real.sq_sqrt h0]
  rw [← Finset.sum_div]
  rw [div_right_comm]
  rw [← half]
  rw [div_self hs]

end M273Guide
