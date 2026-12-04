/- M273 | LayerNorm: shift and scale invariance, zero mean, unit variance | 15-20 min | layer normalization, mean, variance, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, Real.sqrt_mul, Real.sq_sqrt, field_simp, mathlib
GOAL
  Vectors `x : Fin (n + 1) → ℝ` (reals, never floats), `mean x = (∑ i, x i) / (n + 1)`, variance
  `var x = (∑ i, (x i - mean x) ^ 2) / (n + 1)`, `layerNorm eps x i = (x i - mean x) / √(var x + eps)`
  (`eps` is the stabiliser under the root; the learned gain and bias of a transformer's LayerNorm
  are left out). Adding `c` to every entry does not change layerNorm; at `eps = 0` neither does
  scaling by `a > 0` (not true in general for `eps > 0`). The output has mean 0, and at `eps = 0`
  with `var x ≠ 0` variance 1.

GUIDE
  Entries R1–R21: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset Real

namespace M273

-- BEGIN SPEC
noncomputable def mean {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i, x i) / (n + 1)

noncomputable def var {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i, (x i - mean x) ^ 2) / (n + 1)

noncomputable def layerNorm {n : ℕ} (eps : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => (x i - mean x) / √(var x + eps)
-- END SPEC

/- SKELETON · layerNorm_add_const
  1. The mean moves by c. Prove it first:                                   R1 → R2 → R3 → R4
       hm : mean (fun i => x i + c) = mean x + c
     (expose `mean`, split the sum, count the constant sum; `field_simp` closes the goal)
  2. The variance does not move. Prove it next:                             R1, rw [hm], R5
       hv : var (fun i => x i + c) = var x
     (R5 cancels `+ c` in every term; both sides are then equal and it closes the goal)
  3. Equality of functions → one index:                                     funext i
  4. Expose layerNorm; `mean` and `var` stay folded inside it:              R6
  5. Rewrite with both facts; R5 cancels `+ c` and closes the goal:         rw [hm, hv], R5
-/
-- BEGIN SPEC
theorem layerNorm_add_const {n : ℕ} (x : Fin (n + 1) → ℝ) (eps c : ℝ) :
    layerNorm eps (fun i => x i + c) = layerNorm eps x :=
-- END SPEC
  by
    have hm : mean (fun i => x i + c) = mean x + c := by
      unfold mean
      rw [sum_add_distrib]
      simp
      field_simp
    have hv : var (fun i => x i + c) = var x := by
      unfold var
      rw [hm]
      simp only [add_sub_add_right_eq_sub]
    funext i
    unfold layerNorm
    rw [hm, hv]
    simp only [add_sub_add_right_eq_sub]

/- SKELETON · layerNorm_mul_pos
  1. The mean scales by a. Prove it first:                                  R1, R7, R8
       hm : mean (fun i => a * x i) = a * mean x
     (after R8 both sides are equal, and `rw` closes the goal)
  2. The variance scales by a ^ 2. Prove it next:                           R1, rw [hm], R9, R7, R8
       hv : var (fun i => a * x i) = a ^ 2 * var x
     (`rw [← mul_sub]` fails here, because the difference sits under `∑`: use R9;
      after R8 both sides are equal, and `rw` closes the goal)
  3. Equality of functions → one index, then expose layerNorm:              funext i, R6
  4. Rewrite with both facts and drop BOTH `+ 0`:                           rw [hm, hv], simp only [add_zero]
     (`rw [add_zero]` removes only the first one, `a ^ 2 * var x + 0`: see R15)
  5. Split the square root, then `√(a ^ 2)` → `a` (`ha.le : 0 ≤ a`):        R10 → R11
  6. Factor `a` out of the numerator, then cancel it (`ha.ne' : a ≠ 0`);
     `rw` closes the goal:                                                  R9, R12
-/
-- BEGIN SPEC
theorem layerNorm_mul_pos {n : ℕ} (x : Fin (n + 1) → ℝ) (a : ℝ) (ha : 0 < a) :
    layerNorm 0 (fun i => a * x i) = layerNorm 0 x :=
-- END SPEC
  by
    have hm : mean (fun i => a * x i) = a * mean x := by
      unfold mean
      rw [← mul_sum]
      rw [mul_div_assoc]
    have hv : var (fun i => a * x i) = a ^ 2 * var x := by
      unfold var
      rw [hm]
      -- WHY: `simp only`, not `rw`: the difference `a * _ - a * _` sits under `∑`.
      simp only [← mul_sub, mul_pow]
      rw [← mul_sum]
      rw [mul_div_assoc]
    funext i
    unfold layerNorm
    rw [hm, hv]
    -- WHY: two different `+ 0`; `rw [add_zero]` would remove only the first.
    simp only [add_zero]
    rw [sqrt_mul (sq_nonneg a), sqrt_sq ha.le]
    simp only [← mul_sub]
    rw [mul_div_mul_left _ _ ha.ne']

/- SKELETON · mean_layerNorm
  1. The centred entries sum to 0. Prove it first:
       hs : ∑ i, (x i - mean x) = 0
     split the sum, count the constant sum `∑ i, mean x`:                   R13, R3
     expose `mean`, clear the denominator:                                  R1, R4
     `field_simp` leaves `(∑ x_1, x x_1) * (1 - 1) = 0`; finish with `ring`
  2. Expose the outer `mean` (the inner one is hidden in layerNorm), then
     expose layerNorm:                                                      R1, R6
  3. Pull the common divisor `√(var x + eps)` out of the sum:               R14
  4. Use hs, then remove `0 / …` twice; `rw` closes `0 = 0`:                rw [hs], R15
-/
-- BEGIN SPEC
theorem mean_layerNorm {n : ℕ} (x : Fin (n + 1) → ℝ) (eps : ℝ) :
    mean (layerNorm eps x) = 0 :=
-- END SPEC
  by
    have hs : ∑ i, (x i - mean x) = 0 := by
      rw [sum_sub_distrib]
      simp
      unfold mean
      field_simp
      -- WHY: `field_simp` stops at `(∑ x_1, x x_1) * (1 - 1) = 0`.
      ring
    unfold mean
    unfold layerNorm
    rw [← sum_div]
    rw [hs, zero_div, zero_div]

/- SKELETON · var_layerNorm
  Use the theorem above.
  1. Two facts first:
       hv : 0 ≤ var x                  proof: R1, then R16 (it does not unfold `var` by itself)
       hm : mean (layerNorm 0 x) = 0   proof: `exact` mean_layerNorm at eps := 0
  2. Expose the outer `var`, then replace the output's mean by 0:           R1, rw [hm]
  3. Expose layerNorm; drop `- 0` and `+ 0`, split `(… / √…) ^ 2`:          R6, R17
  4. `√(var x) ^ 2` → `var x` (this needs hv):                              R18
  5. Pull `/ var x` out of the sum, then swap the two divisors:             R14, R19
  6. Fold the variance back, then `var x / var x` → `1` with h; `rw` closes
     `1 = 1`:                                                               R20, R21
-/
-- BEGIN SPEC
theorem var_layerNorm {n : ℕ} (x : Fin (n + 1) → ℝ) (h : var x ≠ 0) :
    var (layerNorm 0 x) = 1 :=
-- END SPEC
  by
    -- WHY: `positivity` does not unfold `var`; unfold it first.
    have hv : 0 ≤ var x := by
      unfold var
      positivity
    have hm : mean (layerNorm 0 x) = 0 := mean_layerNorm x 0
    unfold var
    rw [hm]
    unfold layerNorm
    simp only [sub_zero, add_zero, div_pow]
    rw [sq_sqrt hv]
    rw [← sum_div]
    rw [div_right_comm]
    rw [← var]
    rw [div_self h]

end M273

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything is about how `mean` and `var` react. Adding `c` adds `c` to the mean, so every
    `x i - mean x` is unchanged, and so is the variance. Scaling by `a` multiplies the mean by `a`
    and the variance by `a ^ 2`, and `√(a ^ 2 * v) = a * √v` when `a > 0`. The centred entries
    `x i - mean x` sum to `0`. Dividing them by `√(var x)` and squaring divides their sum of squares
    by `var x`.
H2. In the two invariance parts, prove the `mean` fact and then the `var` fact as `have`s, then
    `funext i`, `unfold layerNorm`, `rw [hm, hv]`. Lemmas: `Finset.sum_add_distrib`,
    `Finset.mul_sum` (right to left), `mul_div_assoc`, `Real.sqrt_mul`, `Real.sqrt_sq`,
    `mul_div_mul_left`. Mean zero: `∑ i, (x i - mean x) = 0` by `Finset.sum_sub_distrib` and
    `field_simp`, then `Finset.sum_div` (right to left). Unit variance: `0 ≤ var x` by `positivity`
    after unfolding, `mean_layerNorm x 0`, `Real.sq_sqrt`, `div_right_comm`, fold `var`, `div_self`.
H3. Shift: in `hm`, `rw [sum_add_distrib]; simp` leaves `(∑ x_1, x x_1 + (↑n + 1) * c) / (↑n + 1)`
    on the left, and `field_simp` closes it. `hv` and the last step close with
    `simp only [add_sub_add_right_eq_sub]`.
    Scale: the key line of `hv` is `simp only [← mul_sub, mul_pow]`, and of the end
    `rw [sqrt_mul (sq_nonneg a), sqrt_sq ha.le]`; then `a` cancels by `mul_div_mul_left _ _ ha.ne'`.
    Mean zero: `hs : ∑ i, (x i - mean x) = 0` ends with `field_simp; ring`; the end is
    `rw [← sum_div, hs, zero_div, zero_div]`.
    Unit variance: after `simp only [sub_zero, add_zero, div_pow]`, the key line is
    `rw [sq_sqrt hv, ← sum_div, div_right_comm, ← var, div_self h]`.
-/
