/- M263 | Max-subtracted softmax and log-sum-exp | 15-20 min | softmax, log-sum-exp, numerical stability, Real.exp_sub, Real.log_div, Finset.sup', Finset.single_le_sum, Finset.sum_le_sum, mathlib
GOAL
  Logits `x : Fin (n + 1) → ℝ`, `softmax x i = exp (x i) / ∑ j, exp (x j)`, `lse x = log (∑ j, exp (x j))`
  (log-sum-exp), max `M = univ.sup' univ_nonempty x`. Shifting every logit by `-c` fixes softmax, shifts lse by
  `-c`; each `exp (x i - M) ≤ 1`, `1 ≤ ∑ j, exp (x j - M) ≤ n + 1`, `M ≤ lse x ≤ M + log (n + 1)` (over ℝ).

GUIDE
  Entries R1–R22: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset Real

namespace M263

-- BEGIN SPEC
noncomputable def softmax {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => exp (x i) / ∑ j, exp (x j)

noncomputable def lse {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  log (∑ j, exp (x j))
-- END SPEC

/- SKELETON · softmax_sub_const
  1. Equality of functions → equality at one index `i`:                    funext i
  2. Expose both quotients:                                                R1
  3. Split every `exp (x j - c)` into `exp (x j) / exp c`, under `∑` too:  R2
  4. Pull the common `/ exp c` out of the sum in the denominator:          R3
  5. Cancel `/ exp c` above and below; it needs `exp c ≠ 0`:               R4 → R5
-/
-- BEGIN SPEC
theorem softmax_sub_const {n : ℕ} (x : Fin (n + 1) → ℝ) (c : ℝ) :
    softmax (fun i => x i - c) = softmax x :=
-- END SPEC
  by
    funext i
    unfold softmax
    simp only [exp_sub]
    rw [← sum_div]
    rw [div_div_div_cancel_right₀ (exp_pos c).ne']

/- SKELETON · lse_sub_const
  1. The sum is positive. Prove it first:                                  R6
       hS : 0 < ∑ j, exp (x j)
  2. Expose both logs:                                                     R1
  3. As in softmax_sub_const: split the exponentials, pull out `/ exp c`:  R2, R3
  4. Log of a quotient → difference of logs (hS and `exp c` nonzero):      R4, R7
  5. `log (exp c)` → `c`; what is left is ring arithmetic:                 R8, ring
-/
-- BEGIN SPEC
theorem lse_sub_const {n : ℕ} (x : Fin (n + 1) → ℝ) (c : ℝ) :
    lse x = c + lse (fun i => x i - c) :=
-- END SPEC
  by
    have hS : 0 < ∑ j, exp (x j) := by positivity
    unfold lse
    simp only [exp_sub]
    rw [← sum_div]
    rw [log_div hS.ne' (exp_pos c).ne']
    rw [log_exp]
    ring

/- SKELETON · shifted_exp_bounds
  Below, M is `univ.sup' univ_nonempty x` (the infoview prints `univ.sup' ⋯ x`).
  1. The first conjunct, BEFORE splitting, since the third one reuses it:
       h1 : ∀ i, exp (x i - M) ≤ 1
       proof: intro i, then `exp a ≤ 1` → `a ≤ 0` → `x i ≤ M`, then close:  R9 → R10 → R11
  2. Split into three goals and close the first with h1:                  refine ⟨h1, ?_, ?_⟩
  3. Goal `1 ≤ ∑ j, exp (x j - M)`:
       get the index k where the max is attained                         R12
       the k-th term is at most the sum (terms ≥ 0 by R4's `.le`)        R13
       replace M by `x k` in that fact and in the goal                   R14
       `exp (x k - x k)` → `1` in the fact, then `exact` it              R15
  4. Goal `∑ j, exp (x j - M) ≤ n + 1`:
       sum h1 over all indices                                           R16
       evaluate `∑ j, 1` in that fact, then `exact` it                   R17
       (the constant is 1, so `simp` leaves `↑n + 1` with no product and
       `exact` matches; W6 needs `linarith` only because its constant is 2)
-/
-- BEGIN SPEC
theorem shifted_exp_bounds {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (∀ i, exp (x i - univ.sup' univ_nonempty x) ≤ 1) ∧
      1 ≤ ∑ j, exp (x j - univ.sup' univ_nonempty x) ∧
      ∑ j, exp (x j - univ.sup' univ_nonempty x) ≤ n + 1 :=
-- END SPEC
  by
    have h1 : ∀ i, exp (x i - univ.sup' univ_nonempty x) ≤ 1 := by
      intro i
      rw [exp_le_one_iff]
      rw [sub_nonpos]
      exact le_sup' x (mem_univ i)
    refine ⟨h1, ?_, ?_⟩
    · obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' univ_nonempty x
      -- WHY: name the terms; with `exp_pos _` Lean cannot tell which terms are summed.
      have h2 := single_le_sum (fun j _ => (exp_pos (x j - univ.sup' univ_nonempty x)).le) (mem_univ k)
      rw [hk] at h2 ⊢
      rw [sub_self, exp_zero] at h2
      exact h2
    · have h3 := sum_le_sum (fun j (_ : j ∈ univ) => h1 j)
      simp at h3
      exact h3

/- SKELETON · lse_between_max
  Use the two theorems above (M as in shifted_exp_bounds).
  1. Take the two sum bounds of `shifted_exp_bounds x`:                    R18
  2. Rewrite `lse x` with `lse_sub_const` at `c := M`:                     R19
  3. Expose the remaining `lse`:                                           R1
  4. Split the conjunction:                                                constructor
  5. Lower bound: the log of a sum ≥ 1 is ≥ 0, then finish:                R20, R22
  6. Upper bound: log is monotone (the sum is > 0 by R6), then finish:     R21, R22
-/
-- BEGIN SPEC
theorem lse_between_max {n : ℕ} (x : Fin (n + 1) → ℝ) :
    univ.sup' univ_nonempty x ≤ lse x ∧ lse x ≤ univ.sup' univ_nonempty x + log (n + 1) :=
-- END SPEC
  by
    obtain ⟨-, hlo, hhi⟩ := shifted_exp_bounds x
    rw [lse_sub_const x (univ.sup' univ_nonempty x)]
    unfold lse
    constructor
    · have h := log_nonneg hlo
      linarith
    · have h := log_le_log (by positivity) hhi
      linarith

end M263

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything comes from `exp (a - c) = exp a / exp c` (`Real.exp_sub`): subtracting `c` from every
    logit divides every term by the same `exp c`, which cancels in a ratio (softmax) and becomes
    `- c` under `log` (lse). For the max M: every `x i ≤ M` (`Finset.le_sup'`), and some `x k = M`
    (`Finset.exists_mem_eq_sup'`), so the `k`-th term `exp (x k - M)` is exactly `1`.
H2. Shifts: `unfold`, `simp only [exp_sub]`, `rw [← Finset.sum_div]`, then
    `div_div_div_cancel_right₀` (softmax) or `Real.log_div` and `Real.log_exp` (lse). Bounds: one
    term ≤ the sum (`Finset.single_le_sum`) and termwise ≤ 1 summed (`Finset.sum_le_sum`). Smooth
    max: `lse x = M + log (∑ j, exp (x j - M))` by `lse_sub_const`, then `log` of a number in
    [1, n + 1] is in [0, log (n + 1)].
H3. softmax: `rw [← sum_div, div_div_div_cancel_right₀ (exp_pos c).ne']`.
    lse: `rw [← sum_div, log_div hS.ne' (exp_pos c).ne', log_exp]; ring`.
    Lower sum bound: `obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' univ_nonempty x` and
    `have h2 := single_le_sum (fun j _ => (exp_pos (x j - univ.sup' univ_nonempty x)).le) (mem_univ k)`.
    Upper: `have h3 := sum_le_sum (fun j (_ : j ∈ univ) => h1 j)`, then `simp at h3`.
    Smooth max: `obtain ⟨-, hlo, hhi⟩ := shifted_exp_bounds x`,
    `rw [lse_sub_const x (univ.sup' univ_nonempty x)]`, `unfold lse`, then `log_nonneg hlo` and
    `log_le_log (by positivity) hhi`, each followed by `linarith`.
-/
