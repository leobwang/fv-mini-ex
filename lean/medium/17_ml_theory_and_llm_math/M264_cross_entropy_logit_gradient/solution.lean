/- M264 | The cross-entropy gradient is p minus one-hot | 15-20 min | cross-entropy, softmax, gradient, HasDerivAt, HasDerivAt.fun_sum, HasDerivAt.log, HasDerivAt.congr_deriv, Real.log_div, Fintype.sum_ite_eq', mathlib
GOAL
  Over ℝ (never floats): logits `z : Fin (n + 1) → ℝ`, label `y`, `softmax z i = exp (z i) / ∑ j, exp (z j)`, `lse z = log (∑ j, exp (z j))`,
  cross-entropy `ce z y = lse z - z y`. Prove `ce z y = -log (softmax z y)`; the gradient `g j = softmax z j - if j = y then 1 else 0`
  (p minus one-hot) sums to 0; for every direction `v`, `t ↦ ce (fun j => z j + t * v j) y` has derivative `∑ j, g j * v j` at t = 0 (HasDerivAt).

GUIDE
  Entries R1–R19: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset Real

namespace M264

-- BEGIN SPEC
noncomputable def softmax {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => exp (x i) / ∑ j, exp (x j)

noncomputable def lse {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  log (∑ j, exp (x j))

noncomputable def ce {n : ℕ} (z : Fin (n + 1) → ℝ) (y : Fin (n + 1)) : ℝ :=
  lse z - z y
-- END SPEC

/- SKELETON · ce_eq_neg_log_softmax
  1. The sum is positive. Prove it first:                                  R1
       hS : 0 < ∑ j, exp (z j)
  2. Expose all three definitions at once:                                 R2
  3. Log of the quotient `softmax z y` → difference of logs; it needs
     `exp (z y) ≠ 0` and `hS.ne'`:                                         R3 → R4
  4. `log (exp (z y))` → `z y`; what is left is ring arithmetic:           R5, ring
-/
-- BEGIN SPEC
theorem ce_eq_neg_log_softmax {n : ℕ} (z : Fin (n + 1) → ℝ) (y : Fin (n + 1)) :
    ce z y = -log (softmax z y) :=
-- END SPEC
  by
    have hS : 0 < ∑ j, exp (z j) := by positivity
    unfold ce lse softmax
    rw [log_div (exp_pos (z y)).ne' hS.ne']
    rw [log_exp]
    ring

/- SKELETON · grad_sum_eq_zero
  1. hS as in ce_eq_neg_log_softmax:                                       R1
  2. Sum of differences → difference of sums:                              R6
  3. The one-hot sum `∑ j, if j = y then 1 else 0` → `1`:                  R7
  4. Expose softmax, then pull the common denominator out of the sum:      R2, R8
  5. `S / S` → `1` (needs `hS.ne'`), then `rw` closes `1 - 1 = 0`:         R3 → R9, R10
-/
-- BEGIN SPEC
theorem grad_sum_eq_zero {n : ℕ} (z : Fin (n + 1) → ℝ) (y : Fin (n + 1)) :
    ∑ j, (softmax z j - if j = y then 1 else 0) = 0 :=
-- END SPEC
  by
    have hS : 0 < ∑ j, exp (z j) := by positivity
    rw [sum_sub_distrib]
    rw [Fintype.sum_ite_eq']
    unfold softmax
    rw [← sum_div]
    rw [div_self hS.ne']
    rw [sub_self]

/- SKELETON · ce_hasDerivAt
  Build the derivative from the inside out, then fix its form.
  1. Each logit moves on a line. Prove it first, for every j:
       hline : ∀ j, HasDerivAt (fun t : ℝ => z j + t * v j) (v j) 0
       proof: intro j, then `exact` the derivative of `t * v j`
       shifted by `z j`:                                                   R11 → R12
  2. The sum of exponentials: `exp` of each line, then the sum rule:       R13, R14
  3. Its `log`; the sum at `t = 0` is `≠ 0` by `positivity`:               R15, R1
  4. Subtract the label's line `hline y`; call the result h:               R16
  5. h's function is the goal's with `ce` and `lse` unfolded, so keep it
     and change only the derivative (no `unfold` needed):                  R17
       goal left: h's derivative = ∑ j, (softmax z j - if j = y then 1 else 0) * v j
  6. `z j + 0 * v j` → `z j`, under `∑` too:                               R18
  7. Expose softmax, then multiply out `(… - if …) * v j`:                 R2, R19
  8. As in grad_sum_eq_zero: split the sum, pick the label's term, then
     pull out the denominator; this last `rw` closes the goal:             R6, R7, R8
-/
-- BEGIN SPEC
theorem ce_hasDerivAt {n : ℕ} (z v : Fin (n + 1) → ℝ) (y : Fin (n + 1)) :
    HasDerivAt (fun t : ℝ => ce (fun j => z j + t * v j) y)
      (∑ j, (softmax z j - if j = y then 1 else 0) * v j) 0 :=
-- END SPEC
  by
    have hline : ∀ j, HasDerivAt (fun t : ℝ => z j + t * v j) (v j) 0 := by
      intro j
      exact (hasDerivAt_mul_const (v j)).const_add (z j)
    have hsum := HasDerivAt.fun_sum (fun j (_ : j ∈ univ) => (hline j).exp)
    have h := (hsum.log (by positivity)).sub (hline y)
    -- WHY: `convert h using 1` leaves instance goals; `congr_deriv` keeps h's function as it is.
    refine h.congr_deriv ?_
    simp only [zero_mul, add_zero]
    unfold softmax
    simp only [sub_mul, ite_mul, one_mul, zero_mul, div_mul_eq_mul_div]
    rw [sum_sub_distrib]
    rw [Fintype.sum_ite_eq']
    rw [← sum_div]

end M264

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. With `S = ∑ j, exp (z j)`: `ce z y = log S - z y` and `softmax z y = exp (z y) / S`, so the first part is
    `log (a / b) = log a - log b`. The gradient sums to `S / S - 1`. For the derivative, follow the formula
    from the inside out: line `z j + t * v j` → `exp` → `∑` → `log` → minus the label's line. Then
    `HasDerivAt.congr_deriv` lets you rewrite the derivative Lean built into `∑ j, g j * v j`.
H2. Part 1: `unfold ce lse softmax`, `Real.log_div`, `Real.log_exp`, `ring`. Part 2: `Finset.sum_sub_distrib`,
    `Fintype.sum_ite_eq'`, `← Finset.sum_div`, `div_self`, `sub_self`. Part 3: `hasDerivAt_mul_const`,
    `HasDerivAt.const_add`, `.exp`, `HasDerivAt.fun_sum`, `.log`, `.sub`, `refine h.congr_deriv ?_`, then
    `simp only` with `zero_mul, add_zero` and with `sub_mul, ite_mul, one_mul, zero_mul, div_mul_eq_mul_div`.
H3. Part 1: after the unfold, `rw [log_div (exp_pos (z y)).ne' hS.ne', log_exp]` leaves ring arithmetic.
    Part 2: `have hS : 0 < ∑ j, exp (z j) := by positivity` first. Rewrite until the goal reads
    `(∑ i, exp (z i)) / ∑ j, exp (z j) - 1 = 0`; then `rw [div_self hS.ne', sub_self]` closes it.
    Part 3: `have hsum := HasDerivAt.fun_sum (fun j (_ : j ∈ univ) => (hline j).exp)`, then
    `have h := (hsum.log (by positivity)).sub (hline y)` and `refine h.congr_deriv ?_`. The equation
    left over is Part 2's rewrite chain once `0 * v j` is gone and `* v j` is multiplied in (R18, R19).
-/
