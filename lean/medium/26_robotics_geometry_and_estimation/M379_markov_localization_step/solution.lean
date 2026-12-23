/- M379 | One step of Markov localization is the exact Bayes posterior | 10-15 min | Markov localization, Bayes, Finset.sum, sum_comm, mul_sum, sum_div, stochastic matrix, mathlib
GOAL
  A robot is in one of `n` grid cells. `b i` = P(it is in cell `i`) is its belief, `T i j` = P(end in `j` | start
  in `i`) its motion model, and `L j ≥ 0` the likelihood of one sensor reading in cell `j`. Prove for one step:
  (1) `predict T b`, the belief after the motion, is a belief; (2) so is `update L (predict T b)`, the belief after
  the reading, if the total likelihood `∑ k, L k * predict T b k` is positive; (3) it equals `posterior`, Bayes' rule
  (a conditional probability only if that total is positive; at total 0, both sides are 0 in Lean, as `a / 0 = 0`).
  Exact reals, not floats; how `T` and `L` are obtained is left out.

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M379

-- BEGIN SPEC
/-- `b` is a probability vector: entries `≥ 0`, total `1`. -/
def IsBelief {n : ℕ} (b : Fin n → ℝ) : Prop := (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1

/-- Every row of `T` is a probability vector: `T i j` = P(end in `j` | start in `i`). -/
def IsMotionModel {n : ℕ} (T : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ T i j) ∧ ∀ i, ∑ j, T i j = 1

/-- The belief after one motion. -/
def predict {n : ℕ} (T : Fin n → Fin n → ℝ) (b : Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ i, b i * T i j

/-- The belief after one sensor reading with likelihood `L`. -/
noncomputable def update {n : ℕ} (L b : Fin n → ℝ) : Fin n → ℝ :=
  fun j => L j * b j / ∑ k, L k * b k

/-- Joint weight of: start in `i`, end in `j`, get the reading. -/
def joint {n : ℕ} (b : Fin n → ℝ) (T : Fin n → Fin n → ℝ) (L : Fin n → ℝ) (i j : Fin n) : ℝ :=
  b i * T i j * L j

/-- Bayes' rule: P(end in `j` | the reading), if the total weight (the denominator) is positive.
At total 0 there is no such probability, and Lean's `a / 0 = 0` makes this 0. -/
noncomputable def posterior {n : ℕ} (b : Fin n → ℝ) (T : Fin n → Fin n → ℝ) (L : Fin n → ℝ)
    (j : Fin n) : ℝ :=
  (∑ i, joint b T L i j) / ∑ i, ∑ k, joint b T L i k
-- END SPEC

/- SKELETON · predict_isBelief
  1. Take the two hypotheses apart into four facts:                          R1, R1
       hT0 : ∀ i j, 0 ≤ T i j      hT1 : ∀ i, ∑ j, T i j = 1
       hb0 : ∀ i, 0 ≤ b i          hb1 : ∑ i, b i = 1
  2. Split `IsBelief` into its two parts:                                    R2
  3. Part "≥ 0": take a cell `j`, unfold `predict`                           R3 → R4
       a sum of products of numbers `≥ 0`                                    R5 with R6
  4. Part "total 1": unfold `predict`; the goal is
       ∑ x, ∑ i, b i * T i x = 1                                             R4
       sum over the end cell first (inside)                                  R7
       the factor `b` does not depend on the end cell: pull it out           R8
       every inner sum is a row of `T`; what is left is `hb1`                R9
-/
-- BEGIN SPEC
theorem predict_isBelief {n : ℕ} (T : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (hT : IsMotionModel T) (hb : IsBelief b) : IsBelief (predict T b) :=
-- END SPEC
  by
  obtain ⟨hT0, hT1⟩ := hT
  obtain ⟨hb0, hb1⟩ := hb
  refine ⟨?_, ?_⟩
  · intro j
    simp only [predict]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hb0 i) (hT0 i j)
  · simp only [predict]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    simp only [hT1, mul_one]
    exact hb1

/- SKELETON · update_isBelief
  1. The predicted belief is a belief, by the theorem above:                 R10
       hp0 : ∀ i, 0 ≤ predict T b i     (the second part is not needed)
  2. Split the goal into its two parts:                                      R2
  3. Part "≥ 0": take a cell, unfold `update` only                           R3 → R4
       a quotient of numbers `≥ 0`; the numerator is a product               R11 with R6
  4. Part "total 1": unfold `update` only                                    R4
       all fractions have the same denominator: make them one fraction       R12
       it is `x / x` with `x ≠ 0`                                            R13
-/
-- BEGIN SPEC
theorem update_isBelief {n : ℕ} (T : Fin n → Fin n → ℝ) (b L : Fin n → ℝ)
    (hT : IsMotionModel T) (hb : IsBelief b) (hL : ∀ j, 0 ≤ L j)
    (hZ : 0 < ∑ k, L k * predict T b k) : IsBelief (update L (predict T b)) :=
-- END SPEC
  by
  obtain ⟨hp0, _⟩ := predict_isBelief T b hT hb
  refine ⟨?_, ?_⟩
  · intro j
    simp only [update]
    exact div_nonneg (mul_nonneg (hL j) (hp0 j)) hZ.le
  · simp only [update]
    rw [← Finset.sum_div]
    exact div_self hZ.ne'

/- SKELETON · update_predict_eq_posterior
  1. One fact serves the numerator and the denominator. Prove it for every cell:
       h : ∀ k, L k * predict T b k = ∑ i, joint b T L i k
       proof: take `k`, unfold `predict` and `joint`                         R3 → R4
              push `L k` into the sum                                        R14
              compare the two sums term by term                              R15 → R3 → R16
  2. Unfold `update` and `posterior`                                         R4
  3. Use `h` everywhere, also under `∑ k`; now the two sides differ only in
     the order of the double sum                                             R17
  4. Swap that order; `rw` then closes the goal by itself                    R7
-/
-- BEGIN SPEC
theorem update_predict_eq_posterior {n : ℕ} (T : Fin n → Fin n → ℝ) (b L : Fin n → ℝ) (j : Fin n) :
    update L (predict T b) j = posterior b T L j :=
-- END SPEC
  by
  have h : ∀ k, L k * predict T b k = ∑ i, joint b T L i k := by
    intro k
    simp only [predict, joint]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [update, posterior]
  -- WHY: `rw [h]` would rewrite the numerator only; in the denominator `k` is bound by `∑ k`.
  simp only [h]
  rw [Finset.sum_comm]

end M379

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) Swap the double sum: summed over the end cell, each row of `T` gives 1. (2) `update` divides by its own
    total, so the total is `x / x`; `hZ` says `x ≠ 0`. (3) Push `L k` into the sum that defines `predict`.
H2. (1) R5 with R6; then R7, R8, R9. (2) R10 gives `hp0`; then R11 with R6, and R12, R13. Unfold `update`
    only: `hp0` and `hZ` are about `predict T b` as a whole. (3) Prove `h` from the SKELETON with R14, R15,
    R16; use it with `simp only`, because `rw` cannot rewrite under `∑ k`; finish with R7.
H3. (1) Each term is `≥ 0` by `mul_nonneg (hb0 i) (hT0 i j)`. For the total, after the swap,
    `simp only [← Finset.mul_sum, hT1, mul_one]` leaves exactly `hb1`.
    (2) After R12 the goal is `Z / Z = 1`, where `Z` is the sum in `hZ`; `hZ.ne'` is the proof of `Z ≠ 0`.
    (3) In `h`, after R14 and R15, the goal for one start `i` only reorders a product of `L k`, `b i`, `T i k`.
    The key line after `h` is `simp only [update, posterior, h]`; one swap is left.
-/
