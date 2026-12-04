/- E175 | Rescaling a running exponential | 2-3 min | online softmax, Real.exp, Real.exp_add, sub_add_sub_cancel, Finset.sum_mul, Finset.sum_congr, mathlib
GOAL
  Online softmax (FlashAttention, Triton fused attention) reads the scores `x i : ℝ` of a row block by
  block and keeps the running max `m` and the running sum `ℓ = ∑ i ∈ s, exp (x i - m)` over the set
  `s : Finset ι` of indices seen so far (reals, never floats). When a new block raises the max to `m'`,
  the kernel multiplies `ℓ` by `α = exp (m - m')`. Prove that this gives the sum relative to `m'`:
  first for one term, then for the whole sum.

GUIDE
  Entries R1–R6: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E175

/- SKELETON · exp_rescale
  1. Merge the two exponentials into one:                                   R1
  2. Simplify the exponent; the rewrite closes the goal:                    R2
     (R3 does both steps at once)
-/
-- BEGIN SPEC
-- Models one term of `alpha = tl.math.exp2(m_i - m_ij)`; `l_i = l_i * alpha` (base e, not 2).
theorem exp_rescale (x m m' : ℝ) :
    Real.exp (x - m) * Real.exp (m - m') = Real.exp (x - m') :=
-- END SPEC
  by
    rw [← Real.exp_add, sub_add_sub_cancel]

/- SKELETON · sum_exp_rescale
  1. Move the factor `exp (m - m')` inside the sum:                         R4
  2. Compare the two sums term by term:                                     R5 → R6
  3. One term is `exp_rescale` at `x i` (or R1 → R2 again):                 exact
-/
-- BEGIN SPEC
-- Models `l_i = l_i * alpha` on the running sum `l_i = ∑ exp(x - m_i)` of one row.
theorem sum_exp_rescale {ι : Type} (s : Finset ι) (x : ι → ℝ) (m m' : ℝ) :
    (∑ i ∈ s, Real.exp (x i - m)) * Real.exp (m - m') = ∑ i ∈ s, Real.exp (x i - m') :=
-- END SPEC
  by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    exact exp_rescale (x i) m m'

end E175

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `exp (x - m) * exp (m - m') = exp ((x - m) + (m - m'))`, and the `m` cancels in the exponent.
    For the sum, distribute the factor over the terms and reuse the one-term fact.
H2. One term: `Real.exp_add` right to left (R1), then `sub_add_sub_cancel` (R2); or `simp` with
    `← Real.exp_add` (R3). Sum: `Finset.sum_mul` (R4), then `Finset.sum_congr rfl` (R5): `rw` cannot
    rewrite under the `∑ i`, because the term mentions the bound `i`.
H3. `rw [← Real.exp_add, sub_add_sub_cancel]` for `exp_rescale`; for the sum,
    `rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i hi`, then `exact exp_rescale (x i) m m'`.
-/
