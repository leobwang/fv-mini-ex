/- M289 | The naive shuffle is biased | 15-20 min | PMF, PMF.map, uniformOfFintype, Equiv.Perm, Equiv.swap, tsum_fintype, Finset.sum_filter, decide, ENNReal.toReal, randomized algorithm, mathlib
GOAL
  A classic shuffle bug on 3 cards: for each position `i = 0, 1, 2` in turn, swap the cards at positions
  `i` and `r i`, where `r 0`, `r 1`, `r 2` are drawn independently and uniformly from ALL of {0, 1, 2}
  (27 equally likely triples `r`). `naive r` is the resulting permutation (the card that starts at `p`
  ends at `naive r p`; `*` is composition, rightmost factor first).
  `naiveShuffle` is its output distribution, a `PMF`: a probability in `ℝ≥0∞` (the reals ≥ 0, with ∞) for
  each permutation. Prove that it is not the uniform distribution on the permutations of 3 cards.

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M289

-- BEGIN SPEC
def naive (r : Fin 3 → Fin 3) : Equiv.Perm (Fin 3) :=
  Equiv.swap 2 (r 2) * Equiv.swap 1 (r 1) * Equiv.swap 0 (r 0)

noncomputable def naiveShuffle : PMF (Equiv.Perm (Fin 3)) :=
  (PMF.uniformOfFintype (Fin 3 → Fin 3)).map naive
-- END SPEC

/- SKELETON · naive_biased
  1. Assume the two distributions are equal:                                R1
  2. Compare their values at one permutation, e.g. the identity `1`;
     call the equation `h1`:                                                R2
  3. Work on the left side of `h1`:
       unfold `naiveShuffle`; probability → sum over all draws `r`          R3 → R4 → R5
       evaluate the uniform probabilities (both sides)                      R6
       sum with an `if` → (number of draws giving `1`) • (one probability)  R7 → R8
     `h1` now reads `{a | 1 = naive a}.card • (…)⁻¹ = (…)⁻¹`.
  4. Count those draws by brute force and substitute the count:             R9, rw [hc] at h1
  5. Evaluate the number of permutations (`norm_num` cannot do this one):   R11
     Optional, since `norm_num` in step 6 also knows them: the number of
     draws and the size of `Fin 3`:                                         R10, R12
  6. `h1` is a false equation between numbers of `ℝ≥0∞`.
     Move it to `ℝ`, then compute:                                          R13 → R14
-/
-- BEGIN SPEC
theorem naive_biased : naiveShuffle ≠ PMF.uniformOfFintype (Equiv.Perm (Fin 3)) :=
-- END SPEC
  by
    intro h
    have h1 := DFunLike.congr_fun h 1
    rw [naiveShuffle, PMF.map_apply, tsum_fintype] at h1
    simp only [PMF.uniformOfFintype_apply] at h1
    rw [← Finset.sum_filter, Finset.sum_const] at h1
    -- WHY: `1 = naive r`, not `naive r = 1`: `rw` needs the form that `PMF.map_apply` produced.
    have hc : (Finset.univ.filter fun r => 1 = naive r).card = 4 := by decide
    rw [hc, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin] at h1
    -- WHY: `norm_num` stops at `4 * 27⁻¹ = 6⁻¹` in `ℝ≥0∞`; in `ℝ` it refutes it.
    have h2 := congrArg ENNReal.toReal h1
    norm_num at h2

end M289

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. There are 3³ = 27 equally likely draws and 3! = 6 permutations. Two different distributions differ at
    some point, so pick one permutation and compare the two probabilities there (R1, R2).
H2. At the identity the naive shuffle has probability (number of `r` with `1 = naive r`) / 27. Reach that
    form with R3–R8 at the hypothesis, count with `decide` (R9), and finish in `ℝ` (R13, R14), because
    `norm_num` cannot refute the equation in `ℝ≥0∞`.
H3. `have h1 := DFunLike.congr_fun h 1`, `rw [naiveShuffle, PMF.map_apply, tsum_fintype] at h1`,
    `simp only [PMF.uniformOfFintype_apply] at h1`, `rw [← Finset.sum_filter, Finset.sum_const] at h1`.
    The count is `(Finset.univ.filter fun r => 1 = naive r).card = 4`, with `1` on the left.
-/
