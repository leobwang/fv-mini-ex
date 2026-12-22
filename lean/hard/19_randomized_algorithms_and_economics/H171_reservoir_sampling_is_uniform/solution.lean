/- H171 | Reservoir sampling picks a uniform item | 45-75 min | PMF, PMF.pure, PMF.uniformOfFintype, PMF.map, PMF.bind, induction, Fin.lastCases, Fin.castSucc, Finset.card, ENNReal, randomized algorithm, streaming, mathlib
GOAL
  Reservoir sampling remembers ONE item of a stream. It keeps item 0; when item n + 1 arrives, that item
  replaces the kept one with probability 1/(n + 2). Prove that `reservoir n`, the distribution of the kept
  index after items 0, …, n, is uniform on these n + 1 items (`Fin (n + 1)`), for every n.

GUIDE
  Entries R1–R28: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open scoped ENNReal

namespace H171

/- The definitions
  · A `PMF α` is a probability distribution on `α`: `p a` is the probability of `a`, in `ℝ≥0∞` (the reals
    ≥ 0, with ∞). `PMF.uniformOfFintype α` gives every element of a finite type `α` the same probability.
    `PMF.pure a` gives `a` with probability 1.
  · `pick n s` is the kept index after item n + 1 arrives, if it was `s` before. It draws `j` uniformly
    from the n + 2 values of `Fin (n + 2)`; `.map` turns the draw into the new index. For `j = 0` the new
    item is kept: its index is `Fin.last (n + 1)`, the number n + 1. Otherwise `s` stays: `s.castSucc` is
    the same number, as an element of `Fin (n + 2)`.
  · `reservoir 0` is certainly item 0. `reservoir (n + 1)` draws a sample `s` from `reservoir n`, then the
    new index from `pick n s`; `.bind` is this two-stage draw. -/
-- BEGIN SPEC
noncomputable def pick (n : ℕ) (s : Fin (n + 1)) : PMF (Fin (n + 2)) :=
  (PMF.uniformOfFintype (Fin (n + 2))).map fun j => if j = 0 then Fin.last (n + 1) else s.castSucc

noncomputable def reservoir : (n : ℕ) → PMF (Fin (n + 1))
  | 0 => PMF.pure 0
  | n + 1 => (reservoir n).bind (pick n)
-- END SPEC

/- SKELETON · take_new   (milestone 1: the new item is kept with probability 1/(n + 2), whatever `s` is)
  1. On paper: for which draws `j` is the new item kept? Call that set `S`. Prove first, with `have`,
       hc : (Finset.univ.filter fun j : Fin (n + 2) =>
              Fin.last (n + 1) = if j = 0 then Fin.last (n + 1) else s.castSucc) = S         R7
     checkpoint   ⊢ j ∈ {j | Fin.last (n + 1) = if j = 0 then Fin.last (n + 1) else s.castSucc} ↔ j ∈ S
     Split on `j = 0`. Where `j ≠ 0`, `simp` needs to know that the new index is not an old one:
                                                                                   R8 → R9, R10
  2. Probability → sum over the draws → size of a set, times the weight of one draw
                                                                    R1 → R2 → R3 → R4 → R5 → R6
     checkpoint   ⊢ {a | Fin.last (n + 1) = if a = 0 then Fin.last (n + 1) else s.castSucc}.card •
                      (↑(Fintype.card (Fin (n + 2))))⁻¹ = (↑(n + 2))⁻¹
  3. Put in `S` and its size                                         rw [hc], R11 → R13 → R12
-/
-- MILESTONE (optional: change or delete)
theorem take_new (n : ℕ) (s : Fin (n + 1)) :
    pick n s (Fin.last (n + 1)) = ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hc : (Finset.univ.filter fun j : Fin (n + 2) =>
      Fin.last (n + 1) = if j = 0 then Fin.last (n + 1) else s.castSucc) = {0} := by
    ext j
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj, (Fin.castSucc_ne_last s).symm]
  rw [pick, PMF.map_apply, tsum_fintype]
  -- WHY: the weight sits under `∑`, where `rw` cannot go.
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const]
  rw [hc, Finset.card_singleton, one_smul, Fintype.card_fin]

/- SKELETON · keep_old   (milestone 2: an old item `t` is kept only if it was the sample)
  1. Probability → size of a set, times the weight of one draw        R1 → R2 → R3 → R4 → R5 → R6
     checkpoint   ⊢ {a | t.castSucc = if a = 0 then Fin.last (n + 1) else s.castSucc}.card •
                      (↑(Fintype.card (Fin (n + 2))))⁻¹ =
                        if s = t then ↑(n + 1) * (↑(n + 2))⁻¹ else 0
  2. One goal for `s = t`, one for `s ≠ t`                                                    R14
  3. In each: which draws `j` keep `t`? State the set as in milestone 1 (`have hc : … = …`), prove it,
     and put it in. For `j ≠ 0`, `simp` needs the case hypothesis too: `h` when `s = t`, but
     `Ne.symm h` when `s ≠ t`                                                    R7 → R8 → R9, R10
     Case `s = t`: the size                                               rw [hc], R11, R12 → R13
       checkpoint   ⊢ ↑(n + 2 - 1) * (↑(n + 2))⁻¹ = ↑(n + 1) * (↑(n + 2))⁻¹
       finish                                                                                 R15
     Case `s ≠ t`: the size                                                    rw [hc], R11 → R13
-/
-- MILESTONE (optional: change or delete)
theorem keep_old (n : ℕ) (s t : Fin (n + 1)) :
    pick n s t.castSucc =
      if s = t then ((n + 1 : ℕ) : ℝ≥0∞) * ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [pick, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const]
  split_ifs with h
  · have hc : (Finset.univ.filter fun j : Fin (n + 2) =>
        t.castSucc = if j = 0 then Fin.last (n + 1) else s.castSucc) = {0}ᶜ := by
      ext j
      by_cases hj : j = 0
      · simp [hj, Fin.castSucc_ne_last]
      · simp [hj, h]
    rw [hc, Finset.card_compl, Finset.card_singleton, Fintype.card_fin, nsmul_eq_mul]
    rfl
  · have hc : (Finset.univ.filter fun j : Fin (n + 2) =>
        t.castSucc = if j = 0 then Fin.last (n + 1) else s.castSucc) = ∅ := by
      ext j
      by_cases hj : j = 0
      · simp [hj, Fin.castSucc_ne_last]
      · simp [hj, Ne.symm h]
    rw [hc, Finset.card_empty, zero_smul]

/- SKELETON · res_step   (milestone 3: one step keeps the distribution uniform)
  1. `n + 1` can be cancelled in `ℝ≥0∞`: it is neither 0 nor ∞                                 R16
  2. Probability after two stages → sum over the old sample; put in `hn`
                                                         R1, rw [hn], R17 → R3, then R4 and R12
     checkpoint   ⊢ ∑ x, (↑(n + 1))⁻¹ * (pick n x) i = (↑(n + 2))⁻¹
  3. `i` is the new index or an old one                                                       R18
     3a. New: milestone 1 makes all terms equal. Add them, then cancel
                                        R19, R6 → R20 → R12 → R13, then R23 → R24
       checkpoint before R23   ⊢ ↑(n + 1) * ((↑(n + 1))⁻¹ * (↑(n + 2))⁻¹) = (↑(n + 2))⁻¹
     3b. Old, `t.castSucc`: by milestone 2 only one term is not 0. Isolate it, then cancel
                                                             R19 → R21 → R22, then R23 → R24
       checkpoint before R23   ⊢ (↑(n + 1))⁻¹ * (↑(n + 1) * (↑(n + 2))⁻¹) = (↑(n + 2))⁻¹
-/
-- MILESTONE (optional: change or delete)
theorem res_step (n : ℕ) (hn : reservoir n = PMF.uniformOfFintype (Fin (n + 1))) (i : Fin (n + 2)) :
    reservoir (n + 1) i = ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have ht : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := by finiteness
  rw [reservoir, hn, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
  cases i using Fin.lastCases with
  | last =>
    simp only [take_new]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]
  | cast t =>
    simp only [keep_old]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ t)]
    rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]

/- SKELETON · res_uniform
  Replace the `sorry` after `-- END SPEC` by `by` and indented tactics.
  1. Induction on the number of items; in both cases, compare the probabilities at an index `i`
                                                                                       R25 → R26
     checkpoint   ⊢ (reservoir 0) i = (PMF.uniformOfFintype (Fin (0 + 1))) i
     checkpoint   ih : reservoir n = PMF.uniformOfFintype (Fin (n + 1)) ⊢
                    (reservoir (n + 1)) i = (PMF.uniformOfFintype (Fin (n + 1 + 1))) i
  2. Case `zero`: there is only one index                                              R27 → R28
  3. Case `succ`: milestone 3 for the left side, the uniform weight for the right side
                                                                          rw [milestone 3], R4, R12
-/
-- BEGIN SPEC
theorem res_uniform (n : ℕ) : reservoir n = PMF.uniformOfFintype (Fin (n + 1)) :=
-- END SPEC
  by
    induction n with
    | zero =>
      ext i
      fin_cases i
      simp [reservoir]
    | succ n ih =>
      ext i
      rw [res_step n ih, PMF.uniformOfFintype_apply, Fintype.card_fin]

end H171

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Assume the sample is uniform on n + 1 items. The new item gets probability 1/(n + 2) directly (R2–R6).
    An old item must have been the sample AND survive: 1/(n + 1) · (n + 1)/(n + 2) = 1/(n + 2) (R17).
    So the proof is an induction on n (R25), and one step is a sum over the old sample.
H2. Milestones 1 and 2 count draws: the new item wins for one draw, the old sample for all the others, and
    an item that is neither never wins. Name each set in a `have hc` (R7–R10, W1, W2). In milestone 3, split
    `i` with `Fin.lastCases` (R18): for the new index all terms are equal (R6), for `t.castSucc` one term
    survives (R21, R22). Then cancel n + 1 (R23, R24, W3).
H3. The sets are `{0}`; for `s = t`, `{0}ᶜ`; for `s ≠ t`, `∅`. In milestone 1, for `j ≠ 0`:
    `simp [hj, (Fin.castSucc_ne_last s).symm]`. In milestone 2: `simp [hj, Fin.castSucc_ne_last]` for
    `j = 0`; for `j ≠ 0`, `simp [hj, h]` if `s = t` and `simp [hj, Ne.symm h]` if `s ≠ t`. In milestone 3,
    after `simp only [keep_old]`:
    `simp only [mul_ite, mul_zero]`, `rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ t), ← mul_assoc]`,
    `rw [ENNReal.inv_mul_cancel h0 ht, one_mul]`. The step of the induction is
    `ext i; rw [res_step n ih, PMF.uniformOfFintype_apply, Fintype.card_fin]`.
-/
