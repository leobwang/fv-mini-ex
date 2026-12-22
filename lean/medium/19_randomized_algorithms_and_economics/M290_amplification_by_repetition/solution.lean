/- M290 | Amplifying a one-sided Monte Carlo test | 10-15 min | PMF, PMF.bind, PMF.pure, tsum_bool, recursive definition, induction, ENNReal, gcongr, error amplification, randomized algorithm, mathlib
GOAL
  A randomized yes/no test is a distribution `test : PMF Bool`: `test true` and `test false` are its
  probabilities of accepting and of rejecting, numbers in `ℝ≥0∞` (the reals ≥ 0, with ∞).
  `repeatOr test k` runs the test up to `k` times with fresh randomness and accepts as soon as one run
  accepts; after `k` rejections it rejects. `PMF.pure b` always outputs `b`; `p.bind f` draws `b` from
  `p` and continues with `f b`. Prove:
  - `miss`: `repeatOr test k` rejects with probability exactly `(test false) ^ k`;
  - `miss_le`: if one run rejects with probability at most 1/2 (the error on an input that should be
    accepted), then `repeatOr test k` rejects with probability at most `(1/2) ^ k`;
  - `no_false_pos`: if one run never accepts (an input that should be rejected), neither do `k` runs.
BANNED: try?

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M290

-- BEGIN SPEC
noncomputable def repeatOr (test : PMF Bool) : ℕ → PMF Bool
  | 0 => PMF.pure false
  | k + 1 => test.bind fun b => if b then PMF.pure true else repeatOr test k
-- END SPEC

/- SKELETON · miss
  1. Induction on the number of runs. Two goals:                            R1
  2. No runs: unfold `repeatOr`, evaluate `PMF.pure`, decide the `if`,
     evaluate the power:                                                    R2 → R3 → R4 → R5
  3. `k + 1` runs: unfold one run, then split on its result:                R2 → R6 → R7
       ⊢ test false * (if false = true then (…) else (…)) false +
             test true * (if true = true then (…) else (…)) false = test false ^ (k + 1)
  4. Decide both `if`s:                                                     R4, twice
       ⊢ test false * (repeatOr test k) false + test true * (PMF.pure true) false = (…)
  5. The second term is 0: evaluate `PMF.pure`, then drop the term:         R3 → R4 → R8
       ⊢ test false * (repeatOr test k) false = test false ^ (k + 1)
     (`simp` does steps 4 and 5 at once.)
  6. Use the induction hypothesis, then split the power:                    R9 → R10
-/
-- BEGIN SPEC
theorem miss (test : PMF Bool) (k : ℕ) : repeatOr test k false = test false ^ k :=
-- END SPEC
  by
    induction k with
    | zero => rw [repeatOr, PMF.pure_apply, if_pos rfl, pow_zero]
    | succ k ih =>
      rw [repeatOr, PMF.bind_apply, tsum_bool, if_neg Bool.false_ne_true, if_pos rfl]
      -- An accepting first run contributes `test true * 0`.
      rw [PMF.pure_apply, if_neg Bool.false_ne_true, mul_zero, add_zero]
      -- WHY: `pow_succ'` puts the new factor first, like the goal; `pow_succ` puts it last.
      rw [ih, pow_succ']

/- SKELETON · miss_le
  1. Replace the left side by its exact value (no induction):               R11
       ⊢ test false ^ k ≤ (1 / 2) ^ k
  2. Compare the powers by comparing their bases:                           R12 or R13
-/
-- BEGIN SPEC
theorem miss_le (test : PMF Bool) (h : test false ≤ 1 / 2) (k : ℕ) :
    repeatOr test k false ≤ (1 / 2) ^ k :=
-- END SPEC
  by
    rw [miss]
    gcongr

/- SKELETON · no_false_pos
  1. Induction on the number of runs again:                                 R1
  2. No runs: `PMF.pure false` gives `true` probability 0:                  R2 → R3 → R4
  3. `k + 1` runs: unfold one run, split on its result, decide the `if`s:   R2 → R6 → R7 → R4, twice
       ⊢ test false * (repeatOr test k) true + test true * (PMF.pure true) true = 0
  4. Each term has a factor that is 0, one by the induction hypothesis
     and one by `h`:                                                        R9, rw [h], R8
     (After R7, R14 does all the rest at once.)
-/
-- BEGIN SPEC
theorem no_false_pos (test : PMF Bool) (h : test true = 0) (k : ℕ) : repeatOr test k true = 0 :=
-- END SPEC
  by
    induction k with
    | zero => rw [repeatOr, PMF.pure_apply, if_neg (by decide)]
    | succ k ih =>
      rw [repeatOr, PMF.bind_apply, tsum_bool, if_neg Bool.false_ne_true, if_pos rfl]
      rw [ih, h, mul_zero, zero_mul, add_zero]

end M290

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `repeatOr` is defined by recursion on the number of runs, so use induction on `k` (R1). `k + 1` runs
    reject when the first run rejects AND the other `k` runs reject. `miss_le` needs no induction of its
    own: it follows from `miss` (R11).
H2. In the step, turn the probability into two terms, one per result of the first run (R2, R6, R7). For
    `miss`, the term for an accepting first run is 0 (R3, R4, R8), and the induction hypothesis rewrites the
    other one (R9). For `no_false_pos`, both terms are 0 (R9 and `rw [h]`, then R8).
H3. Step of `miss`: `rw [repeatOr, PMF.bind_apply, tsum_bool]`, then `simp`, then `rw [ih, pow_succ']`.
    `miss_le`: `rw [miss]`, then `gcongr`. Step of `no_false_pos`: the same first `rw`, then `simp [h, ih]`.
-/
