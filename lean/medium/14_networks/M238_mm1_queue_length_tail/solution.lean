/- M238 | M/M/1: the chance that k or more packets are in the system is ρ^k | 15-20 min | networks, queueing, M/M/1, geometricMeasure, Measure.real, unitInterval, probReal_compl_eq_one_sub, sum_measureReal_singleton, geom_sum_mul_neg, mathlib
GOAL
  An M/M/1 queue has one server. Packets arrive at random at rate `lam` and are served at rate `mu`, with
  `0 < lam < mu`. Its utilisation is ρ = `lam / mu`. In the long run, `n` packets are in the system (in service
  or waiting behind it) with probability `(1 - ρ) * ρ ^ n`; this is taken as given.
  Prove that `k` or more packets are in the system with probability `ρ ^ k`. A router designer reads off
  from this how large a buffer has to be, so that it is rarely full.

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open MeasureTheory ProbabilityTheory

namespace M238

/- MODEL: the number of packets in the system in the long run is a random number `n : ℕ`, so its law is a
  probability measure on ℕ.
  · Mathlib has this law under the name `geometricMeasure q`: for `q ≠ 0` it gives the single number `n` the
    probability `(1 - q) ^ n * q`. With `q = 1 - ρ` that is `ρ ^ n * (1 - ρ)`.
  · The parameter `q` is not a plain real number. It has type `unitInterval`: a real number packed together with
    a proof that it lies between 0 and 1.
  · `(geometricMeasure q).real s` is the probability of the set `s`, as a real number.
-/

-- BEGIN SPEC
-- The parameter `1 - ρ`, packed with the proofs of `0 ≤ 1 - ρ` and `1 - ρ ≤ 1`.
-- It is the probability that the system is empty.
noncomputable def p (lam mu : ℝ) (hl : 0 < lam) (hlm : lam < mu) : unitInterval :=
  ⟨1 - lam / mu,
    sub_nonneg.mpr ((div_le_one (hl.trans hlm)).mpr hlm.le),
    sub_le_self 1 (div_pos hl (hl.trans hlm)).le⟩
-- END SPEC

/- SKELETON · tail
  Replace the `sorry` by `by` and indented tactics.
  "`k` or more" is an infinite set of numbers. Its complement "fewer than `k`" is finite, so compute that.
  1. The formula for one number, `(1 - q) ^ n * q`, needs `q ≠ 0`. Prove it first:
       hp : p lam mu hl hlm ≠ 0
     a. Assume it is 0, and read that as an equation `h0 : 1 - lam / mu = 0` in ℝ:     R3 → R4
     b. `0 < mu` gives `h1 : lam / mu < 1`, which contradicts `h0`:                    R1 → R2 → R5
  2. State the event as a complement, and prove it number by number:                   R6 → R7
       hset : {n | k ≤ n} = (↑(Finset.range k) : Set ℕ)ᶜ
  3. Use `hset`, then turn the complement into `1 - …`:                                rw [hset], R8
       checkpoint: ⊢ 1 - (geometricMeasure (p lam mu hl hlm)).real ↑(Finset.range k) = (lam / mu) ^ k
  4. Split the finite set into single numbers, and put in the formula (here `hp` is used):   R9 → R10
  5. The factor `↑(p …)` does not depend on the number. Move it out of the sum:        R11
       checkpoint: ⊢ 1 - (∑ i ∈ Finset.range k, (1 - ↑(p lam mu hl hlm)) ^ i) * ↑(p lam mu hl hlm) = (lam / mu) ^ k
  6. State which number `↑(p …)` is. Rewrite with it, and tidy up `1 - (1 - …)`:       R12 → rw [hq] → R13
       hq : (p lam mu hl hlm : ℝ) = 1 - lam / mu
       checkpoint: ⊢ 1 - (∑ i ∈ Finset.range k, (lam / mu) ^ i) * (1 - lam / mu) = (lam / mu) ^ k
  7. Sum the finite geometric series, and tidy up once more:                           R14 → R13
-/
-- BEGIN SPEC
-- In the long run, `k` or more packets are in the system with probability `ρ ^ k`.
theorem tail (lam mu : ℝ) (hl : 0 < lam) (hlm : lam < mu) (k : ℕ) :
    (geometricMeasure (p lam mu hl hlm)).real {n | k ≤ n} = (lam / mu) ^ k :=
-- END SPEC
  by
    have hp : p lam mu hl hlm ≠ 0 := by
      intro h
      have h0 : 1 - lam / mu = 0 := congrArg Subtype.val h
      have h1 : lam / mu < 1 := (div_lt_one (hl.trans hlm)).mpr hlm
      linarith
    have hset : {n | k ≤ n} = (↑(Finset.range k) : Set ℕ)ᶜ := by
      ext n
      simp
    rw [hset, probReal_compl_eq_one_sub (Finset.measurableSet _)]
    rw [← sum_measureReal_singleton]
    -- WHY: `simp only`, not `rw`: the formula is applied under the `∑`, to its bound variable.
    simp only [geometricMeasure_real_singleton hp]
    rw [← Finset.sum_mul]
    have hq : (p lam mu hl hlm : ℝ) = 1 - lam / mu := rfl
    rw [hq, sub_sub_cancel]
    rw [geom_sum_mul_neg, sub_sub_cancel]

end M238

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not sum the infinite tail. The numbers that are not `k` or more are `0, 1, …, k-1`, a finite set, and the
    two probabilities add up to 1 (R8).
H2. The probability of a finite set is the sum of the probabilities of its elements (R9). Each of them is given by
    `geometricMeasure_real_singleton`, which needs `p … ≠ 0` (R10). If it were 0, then `lam / mu` would be 1
    (R3, R4). What is left is a finite geometric series times a constant (R11, R14).
H3. For `hp`: `intro h`, `have h0 : 1 - lam / mu = 0 := congrArg Subtype.val h`,
    `have h1 : lam / mu < 1 := (div_lt_one (hl.trans hlm)).mpr hlm`, `linarith`. For `hset`: `ext n; simp`.
    Then `rw [hset, probReal_compl_eq_one_sub (Finset.measurableSet _), ← sum_measureReal_singleton]` and
    `simp only [geometricMeasure_real_singleton hp]`. After R11, state
    `hq : (p lam mu hl hlm : ℝ) = 1 - lam / mu`, which is proved by `rfl` (R12).
-/
