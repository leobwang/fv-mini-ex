/- H220 | How many RANSAC iterations are enough | 45-75 min | Fintype.piFinset, Finset.card_compl, counting functions, Nat.cast_sub, push_cast, Real.log, div_le_iff_of_neg, probability by counting, RANSAC, robotics, mathlib
GOAL
  RANSAC fits a model to N data points, some of them outliers (wrong matches). It repeats k times: draw a
  sample of n points and fit a model to it. The sample is minimal: n is the smallest number of points that
  determines a model (2 for a line in the plane). Here n is any number ≥ 1. One clean sample, with inliers
  (good points) only, is enough, so how large must k be?
  Points are `Fin N`; `I : Finset (Fin N)` holds the inliers, `I.card` of them. A sample is a function
  `Fin n → Fin N` and a run is `r : Fin k → Fin n → Fin N`, where `r i j` is the j-th point of the i-th
  sample. All runs are equally likely: points are drawn uniformly, with replacement. `success I r` says that
  some sample is clean, and `successProb I n k` is (number of successful runs) / (number of runs).
  Prove the standard bound: with inlier ratio w = `I.card / N`, 0 < w < 1, and a wanted confidence p < 1, if
  log(1 - p) / log(1 - w ^ n) ≤ k, then a run of k samples succeeds with probability at least p.
  Not modelled: drawing without replacement, noise in the inliers, and the fitting itself. A clean sample can draw
  the same point twice, and then it does not determine a model: the bound is about clean samples only.

GUIDE
  Entries R1–R30: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset

namespace H220

-- BEGIN SPEC
abbrev success {N n k : ℕ} (I : Finset (Fin N)) (r : Fin k → Fin n → Fin N) : Prop :=
  ∃ i, ∀ j, r i j ∈ I

noncomputable def successProb {N : ℕ} (I : Finset (Fin N)) (n k : ℕ) : ℝ :=
  ((univ.filter fun r : Fin k → Fin n → Fin N => success I r).card : ℝ) /
    (Fintype.card (Fin k → Fin n → Fin N) : ℝ)
-- END SPEC

/- SKELETON · card_clean   (milestone 1; card_fail uses it)
  1. Prove that the filter is a set of the form `Fintype.piFinset fun _ => …`:
       h : (univ.filter fun s : Fin n → Fin N => ∀ j, s j ∈ I) = Fintype.piFinset fun _ => I
       compare the members, then evaluate both memberships:                          R1 → R2 → R3
  2. Substitute, then count the functions with all values in I:                      rw [h], R4
-/
-- MILESTONE (optional: change or delete)
-- the clean samples: each of the n points is one of the inliers
theorem card_clean {N n : ℕ} (I : Finset (Fin N)) :
    (univ.filter fun s : Fin n → Fin N => ∀ j, s j ∈ I).card = I.card ^ n := by
  have h : (univ.filter fun s : Fin n → Fin N => ∀ j, s j ∈ I) =
      Fintype.piFinset fun _ => I := by
    ext s
    simp only [mem_filter, mem_univ, true_and]
    rw [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset_const]

/- SKELETON · card_fail   (milestone 2; uses milestone 1; successProb_eq uses it)
  1. A run fails when EVERY sample is outside the set of clean samples, so the failed runs are a
     `piFinset` too, now with functions `Fin k → (Fin n → Fin N)`:
       h : (univ.filter fun r : Fin k → Fin n → Fin N => ¬ success I r) =
             Fintype.piFinset fun _ => (univ.filter fun s : Fin n → Fin N => ∀ j, s j ∈ I)ᶜ
       compare the members, evaluate the memberships (`simp only` also takes `mem_compl`):
                                                                                     R1 → R3 → R5 with R2
         ⊢ ¬success I r ↔ ∀ (a : Fin k), ¬∀ (j : Fin n), r a j ∈ I
       move `¬` inside. `success` is an `abbrev`, so `rw` sees the `∃` in it without unfolding:   R7
       (to see the `∃` yourself, unfold `success` first with R6; the proof does not need it)
  2. Substitute, then count the functions:                                           rw [h], R4
  3. Count the complement, and the clean samples inside it:                          R8, milestone 1
       ⊢ (Fintype.card (Fin n → Fin N) - #I ^ n) ^ k = (N ^ n - #I ^ n) ^ k
  4. Count all samples:                                                              R9 → R10
-/
-- MILESTONE (optional: change or delete)
-- the failed runs: each of the k samples is one of the N ^ n - I.card ^ n samples that are not clean
theorem card_fail {N n k : ℕ} (I : Finset (Fin N)) :
    (univ.filter fun r : Fin k → Fin n → Fin N => ¬ success I r).card =
      (N ^ n - I.card ^ n) ^ k := by
  have h : (univ.filter fun r : Fin k → Fin n → Fin N => ¬ success I r) =
      Fintype.piFinset fun _ => (univ.filter fun s : Fin n → Fin N => ∀ j, s j ∈ I)ᶜ := by
    ext r
    rw [Fintype.mem_piFinset]
    simp only [mem_compl, mem_filter, mem_univ, true_and]
    rw [not_exists]
  rw [h, Fintype.card_piFinset_const]
  rw [card_compl, card_clean]
  rw [Fintype.card_pi_const, Fintype.card_fin]

/- SKELETON · successProb_eq   (milestone 3; uses milestone 2; the main theorem uses it)
  1. Count all runs. They are functions into functions, so R9 is needed twice:
       hT : Fintype.card (Fin k → Fin n → Fin N) = (N ^ n) ^ k                       R9, R9 → R10
  2. Successful runs + failed runs = all runs, then put in the counts:             R11, milestone 2, R12, rw [hT]
       hs : #{r | success I r} + (N ^ n - #I ^ n) ^ k = (N ^ n) ^ k
  3. The subtraction in ℕ is a true one:   hle : I.card ^ n ≤ N ^ n                  R13 → R14
  4. Cast `hs` to ℝ, and solve it for the number of successful runs:                 R15 → R16 → R17
  5. Unfold `successProb`, rewrite with `hT` and step 4, push the casts in:          R6, rw [hT], R16
       ⊢ ((↑N ^ n) ^ k - (↑N ^ n - ↑(#I) ^ n) ^ k) / (↑N ^ n) ^ k = 1 - (1 - (↑(#I) / ↑N) ^ n) ^ k
  6. Simplify the fraction:                                                          R18 → R19 with R20 → R21
       ⊢ 1 - ((↑N ^ n - ↑(#I) ^ n) / ↑N ^ n) ^ k = 1 - (1 - (↑(#I) / ↑N) ^ n) ^ k
     and the same three steps once more, on the inner fraction.
-/
-- MILESTONE (optional: change or delete)
-- the exact probability: 1 - (chance that one sample is not clean) ^ k
theorem successProb_eq {N : ℕ} (I : Finset (Fin N)) (n k : ℕ) (hN : 0 < N) :
    successProb I n k = 1 - (1 - ((I.card : ℝ) / N) ^ n) ^ k := by
  have hT : Fintype.card (Fin k → Fin n → Fin N) = (N ^ n) ^ k := by
    rw [Fintype.card_pi_const, Fintype.card_pi_const, Fintype.card_fin]
  have hs := card_filter_add_card_filter_not (s := univ)
    fun r : Fin k → Fin n → Fin N => success I r
  rw [card_fail, card_univ, hT] at hs
  -- WHY: subtraction in ℕ stops at 0, so it agrees with subtraction in ℝ only under `hle`
  have hle : I.card ^ n ≤ N ^ n := Nat.pow_le_pow_left (card_finset_fin_le I) n
  have hr := congrArg (Nat.cast : ℕ → ℝ) hs
  push_cast [Nat.cast_sub hle] at hr
  rw [successProb, hT, eq_sub_of_add_eq hr]
  push_cast
  rw [sub_div, div_self (by positivity), ← div_pow]
  rw [sub_div, div_self (by positivity), ← div_pow]

/- SKELETON · le_of_log_ratio_le   (milestone 4; independent of 1-3; the main theorem uses it)
  1. The denominator is negative:   hneg : Real.log (1 - q) < 0                      R22, bounds by R26
  2. Clear the denominator in `h`. The sides trade places:                           R23
       h : ↑k * Real.log (1 - q) ≤ Real.log (1 - p)
  3. Move `k` into the logarithm, then drop both logarithms:                         R24 → R25 (R30, R26)
       h : (1 - q) ^ k ≤ 1 - p
  4. Rearrange:                                                                      R26
-/
-- MILESTONE (optional: change or delete)
-- the logarithms: q is the chance that one sample is clean
theorem le_of_log_ratio_le {p q : ℝ} {k : ℕ} (hp : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (h : Real.log (1 - p) / Real.log (1 - q) ≤ k) : p ≤ 1 - (1 - q) ^ k := by
  have hneg : Real.log (1 - q) < 0 := Real.log_neg (by linarith) (by linarith)
  -- WHY: dividing by a negative number turns `≤` around
  rw [div_le_iff_of_neg hneg] at h
  rw [← Real.log_pow] at h
  rw [Real.log_le_log_iff (pow_pos (by linarith) k) (by linarith)] at h
  linarith

/- SKELETON · ransac_trials_enough
  Milestones 3 and 4 are used here.
  1. There is at least one point:   hN : 0 < N                                       R27
  2. The inlier ratio lies strictly between 0 and 1:
       hw0 : 0 < (I.card : ℝ) / N                                                    R20
       hw1 : (I.card : ℝ) / N < 1                                                    R28 → R29
  3. So does its n-th power (this needs n ≠ 0, from `hn`):                           R30, R27
  4. Replace `successProb` by its exact value:                                       milestone 3
       ⊢ p ≤ 1 - (1 - (↑(#I) / ↑N) ^ n) ^ k
  5. This is milestone 4 with q = w ^ n:                                             exact, milestone 4
-/
-- BEGIN SPEC
theorem ransac_trials_enough {N : ℕ} (I : Finset (Fin N)) (hI : 0 < I.card) (hIN : I.card < N)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {p : ℝ} (hp : p < 1)
    (hk : Real.log (1 - p) / Real.log (1 - ((I.card : ℝ) / N) ^ n) ≤ k) :
    p ≤ successProb I n k :=
-- END SPEC
  by
    have hN : 0 < N := by omega
    have hw0 : 0 < (I.card : ℝ) / N := by positivity
    have hw1 : (I.card : ℝ) / N < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast hIN
    have hq1 : ((I.card : ℝ) / N) ^ n < 1 := pow_lt_one₀ hw0.le hw1 (by omega)
    rw [successProb_eq I n k hN]
    exact le_of_log_ratio_le hp (pow_pos hw0 n) hq1 hk

end H220

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Count the FAILED runs. A run fails when each of its k samples is not clean, and the k choices are
    independent, so the count is a k-th power. "Every value of a function lies in a set" is what
    `Fintype.piFinset` describes (R3, R4). The logarithms are a separate question about real numbers.
H2. Milestone 1: the clean samples are the functions with all values in `I`, so there are `I.card ^ n` (R1–R4).
    Milestone 2: the same trick one level up, with the complement of the clean samples (R5–R10).
    Milestone 3: successful + failed = all (R11). Cast to ℝ (R15, R16 with `Nat.cast_sub`), solve for the
    successful runs (R17), divide (R18–R21). Milestone 4: `Real.log (1 - q)` is negative, so clearing the
    denominator turns the inequality around (R22, R23); then R24, R25. Main theorem: 3, then 4 with
    q = (I.card / N) ^ n; what is left is 0 < q < 1 (R20, R28–R30).
H3. Milestone 1: `have h : … = Fintype.piFinset fun _ => I`, by `ext s`,
    `simp only [mem_filter, mem_univ, true_and]`, `rw [Fintype.mem_piFinset]`; then
    `rw [h, Fintype.card_piFinset_const]`. Milestone 2, after `h`: `rw [card_compl, card_clean]`.
    Milestone 3: `have hs := card_filter_add_card_filter_not (s := univ) fun r : Fin k → Fin n → Fin N =>
    success I r`, `rw [card_fail, card_univ, hT] at hs`; after the cast, `push_cast [Nat.cast_sub hle] at hr`
    and `rw [successProb, hT, eq_sub_of_add_eq hr]`.
    Milestone 4: `rw [div_le_iff_of_neg hneg, ← Real.log_pow, Real.log_le_log_iff (pow_pos (by linarith) k)
    (by linarith)] at h`.
    Main: `rw [successProb_eq I n k hN]`, `exact le_of_log_ratio_le hp (pow_pos hw0 n) hq1 hk`.
-/
