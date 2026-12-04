/- E151 | Softmax is an order-preserving probability vector | 3 min | softmax, Real.exp, unfold, positivity, Finset.sum_div, div_self, gcongr, mathlib
GOAL
  Logits are a real vector `x : Fin (n + 1) → ℝ` (n + 1 ≥ 1 scores; reals, never floats), and
  `softmax x i = exp (x i) / ∑ j, exp (x j)`, where `∑ j` runs over all n + 1 indices. Prove that
  `softmax x` is a probability vector (every entry `> 0`, entries sum to `1`: the normalisation of
  M150's Boltzmann weights) and that it preserves order, `x i ≤ x j → softmax x i ≤ softmax x j`, so
  the largest logit gets the largest probability.

GUIDE
  Entries R1–R6: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset Real

namespace E151

-- BEGIN SPEC
noncomputable def softmax {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => exp (x i) / ∑ j, exp (x j)
-- END SPEC

/- SKELETON · softmax_is_distribution
  1. The denominator is positive. Prove it once, BEFORE splitting:          R2
       hS : 0 < ∑ j, exp (x j)
  2. Split the conjunction; the first goal starts with `∀ i`:               refine ⟨?_, ?_⟩, intro i
  3. Goal `0 < softmax x i`: expose the quotient, then close it:            R1 → R2
  4. Goal `∑ i, softmax x i = 1`:
       expose the quotients under the sum                                  R1
       pull the common denominator out of the sum                          R3
       turn hS into `≠ 0`, then `S / S` → `1` (the rewrite closes `1 = 1`)  R4 → R5
-/
-- BEGIN SPEC
theorem softmax_is_distribution {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (∀ i, 0 < softmax x i) ∧ ∑ i, softmax x i = 1 :=
-- END SPEC
  by
    have hS : 0 < ∑ j, exp (x j) := by positivity
    refine ⟨?_, ?_⟩
    · intro i
      unfold softmax
      positivity
    · unfold softmax
      rw [← Finset.sum_div, div_self hS.ne']

/- SKELETON · softmax_le_softmax
  1. Expose both quotients:                                                 R1
  2. Peel the common denominator and `exp`; `h` closes what is left:        R6
-/
-- BEGIN SPEC
theorem softmax_le_softmax {n : ℕ} (x : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) (h : x i ≤ x j) :
    softmax x i ≤ softmax x j :=
-- END SPEC
  by
    unfold softmax
    gcongr

end E151

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both statements are about quotients `exp (x i) / S` with one common `S = ∑ j, exp (x j)`, and
    `unfold softmax` shows them (R1). `S > 0` because there is at least one index (`Fin (n + 1)`)
    and every `exp` is positive; `positivity` knows both (R2).
H2. Sum: `∑ i, a i / S = (∑ i, a i) / S` (`Finset.sum_div`, right to left, R3), which is `S / S`,
    and `div_self` needs `S ≠ 0` (R4, R5). Order: `gcongr` turns `exp a / S ≤ exp b / S` into
    `a ≤ b` (R6).
H3. `have hS : 0 < ∑ j, exp (x j) := by positivity`; after `unfold softmax` the sum goal is closed by
    `rw [← Finset.sum_div, div_self hS.ne']`, the positivity goal by `positivity`, and the order goal
    by `gcongr`.
-/
