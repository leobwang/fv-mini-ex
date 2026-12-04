/- H161 | Speculative decoding samples exactly from the target model | 45-75 min | speculative decoding, rejection sampling, total probability, min/max case analysis, division by zero, Finset.sum_ite_eq', Finset.sum_eq_zero_iff_of_nonneg, mul_div_cancel₀, max_sub_min_eq_abs', mathlib
GOAL
  Over ℝ (reals, never floats), on a finite vocabulary `V`: target `p` and draft `q : V → ℝ` are distributions
  (entries `≥ 0`, sum `1`). One step draws `x' ~ q`, keeps it with probability `accept p q x' = min 1 (p x' / q x')`,
  else outputs a draw from `resid p q x = max (p x - q x) 0 / Z p q`, where `Z p q = ∑ y, max (p y - q y) 0`.
  `specLaw p q x` is the output law: total probability over `x'` and the coin. Prove `specLaw p q x = p x` for all
  `x`, and the acceptance rate `∑ y, q y * accept p q y = 1 - (1 / 2) * ∑ y, |p y - q y|`.

GUIDE
  Entries R1–R27: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset

namespace H161

-- `specLaw p q x` sums over the draft token `x'` (probability `q x'`) and the coin: kept with probability
-- `accept p q x'`, giving `x` exactly when `x' = x`; rejected with probability `1 - accept p q x'`, giving
-- `x` with probability `resid p q x`. Lean's `a / 0 = 0` makes `accept` and `resid` total.
-- BEGIN SPEC
noncomputable def accept {V : Type} (p q : V → ℝ) (x : V) : ℝ :=
  min 1 (p x / q x)

noncomputable def Z {V : Type} [Fintype V] (p q : V → ℝ) : ℝ :=
  ∑ y, max (p y - q y) 0

noncomputable def resid {V : Type} [Fintype V] (p q : V → ℝ) (x : V) : ℝ :=
  max (p x - q x) 0 / Z p q

noncomputable def specLaw {V : Type} [Fintype V] [DecidableEq V] (p q : V → ℝ) (x : V) : ℝ :=
  ∑ x', q x' * (accept p q x' * (if x' = x then 1 else 0) + (1 - accept p q x') * resid p q x)
-- END SPEC

-- MILESTONE (optional: change or delete)
/- SKELETON · q_mul_accept
  1. Expose `accept`:                                                                    R1
  2. Split `hqx : 0 ≤ q x` into the cases `h0 : 0 = q x` and `hpos : 0 < q x`:              R2
  3. Case `0 = q x`: replace `q x` by `0` (the `p x / 0` that appears is a real
     number, `0` in Lean), then `0 * …` → `0`:                                            R3, R4
       the goal becomes  0 = min (p x) 0
     `rw [min_eq_right hpx]` turns it into `0 = 0`, which `rw` closes:                    R5
  4. Case `0 < q x`: multiply `q x` into the min, then `q x * 1` → `q x` and
     `q x * (p x / q x)` → `p x` (the cancellation needs `hpos.ne'`):                     R7, R4, R8
       the goal becomes  min (q x) (p x) = min (p x) (q x)
     swap the arguments of the left `min`; `rw` closes the goal:                          R9
-/
theorem q_mul_accept {V : Type} (p q : V → ℝ) (x : V) (hpx : 0 ≤ p x) (hqx : 0 ≤ q x) :
    q x * accept p q x = min (p x) (q x) := by
  unfold accept
  rcases hqx.eq_or_lt with h0 | hpos
  · -- WHY: `rcases` gives `0 = q x`, with `0` on the left, so rewrite right to left.
    rw [← h0, zero_mul, min_eq_right hpx]
  · rw [mul_min_of_nonneg _ _ hqx, mul_one, mul_div_cancel₀ _ hpos.ne', min_comm]

-- MILESTONE (optional: change or delete)
/- SKELETON · min_add_excess
  1. Split on the order of `a` and `b`:                                                  R10
  2. Case `a ≤ b`: `min a b` → `a`, and `max (a - b) 0` → `0`, with the side fact
     `a - b ≤ 0` proved in place by `linarith`; `ring` closes `a + 0 = a`:                  R5, R6, ring
  3. Case `b ≤ a`: `min a b` → `b`, and `max (a - b) 0` → `a - b`; `ring` closes
     `b + (a - b) = a`:                                                                   R5, R6, ring
-/
theorem min_add_excess (a b : ℝ) : min a b + max (a - b) 0 = a := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring

-- MILESTONE (optional: change or delete)
/- SKELETON · specLaw_split
  Prove q_mul_accept first; step 5 uses it.
  1. Expose `specLaw`:                                                                   R1
  2. Multiply `q x'` into the bracket and into the `if`, under `∑`:                       R11
       the goal becomes
       ∑ x_1, ((if x_1 = x then q x_1 * accept p q x_1 else 0) + q x_1 * ((1 - accept p q x_1) * resid p q x)) = …
  3. Split that sum in two:                                                              R12
  4. In the first sum only the term `x_1 = x` survives; drop its `x ∈ univ` test:          R13, R14
  5. `q x * accept p q x` → `min (p x) (q x)` by q_mul_accept at `x` (with `hp x`, `hq x`),
     then push `* resid p q x` into the sum on the right:                                  R15, R16
  6. The sides now differ only in grouping, `q i * ((1 - a) * r)` against
     `q i * (1 - a) * r`; `simp only [mul_assoc]` closes the goal:                          R17
-/
theorem specLaw_split {V : Type} [Fintype V] [DecidableEq V] (p q : V → ℝ) (x : V)
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) :
    specLaw p q x = min (p x) (q x) + (∑ x', q x' * (1 - accept p q x')) * resid p q x := by
  unfold specLaw
  simp only [mul_add, mul_ite, mul_one, mul_zero]
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ x), q_mul_accept p q x (hp x) (hq x), sum_mul]
  simp only [mul_assoc]

-- MILESTONE (optional: change or delete)
/- SKELETON · rejection_mass
  Prove q_mul_accept and min_add_excess first.
  1. The accepted mass at every token, from q_mul_accept:                                R18
       h1 : ∀ y, q y * accept p q y = min (p y) (q y)
  2. Accepted plus residual mass is all of `p`:                                          have
       h2 : ∑ y, min (p y) (q y) + Z p q = 1
     proof: expose `Z`, join the two sums into one, rewrite every term with
     min_add_excess (under `∑`), then `exact hp1`:                                        R1, R12, R19
  3. `q x' * (1 - accept p q x')` → `q x' - min (p x') (q x')` under `∑`: one `simp only`
     with `mul_sub`, `mul_one` and `h1`:                                                  R11, R19
  4. Split the sum:                                                                      R20
       the goal becomes  ∑ x, q x - ∑ x, min (p x) (q x) = Z p q
  5. Finish with `linarith` (it uses h2 and hq1):                                        R21
-/
theorem rejection_mass {V : Type} [Fintype V] (p q : V → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) (hp1 : ∑ y, p y = 1) (hq1 : ∑ y, q y = 1) :
    ∑ x', q x' * (1 - accept p q x') = Z p q := by
  have h1 : ∀ y, q y * accept p q y = min (p y) (q y) := fun y => q_mul_accept p q y (hp y) (hq y)
  have h2 : ∑ y, min (p y) (q y) + Z p q = 1 := by
    unfold Z
    rw [← sum_add_distrib]
    -- WHY: `rw [min_add_excess]` cannot reach the bound `x` under `∑`; `simp only` can.
    simp only [min_add_excess]
    exact hp1
  simp only [mul_sub, mul_one, h1]
  rw [sum_sub_distrib]
  linarith

-- MILESTONE (optional: change or delete)
/- SKELETON · Z_mul_resid
  1. Expose `resid`:                                                                     R1
  2. Split on whether `Z p q = 0`:                                                       R22
  3. Case `hZ : Z p q = 0`: `rw [hZ]`, then `0 * …` → `0`:                                 R4
       the goal becomes  0 = max (p x - q x) 0
     expose `Z` in hZ; a zero sum of terms `≥ 0` (by `le_max_right`) has every
     term zero; `exact` the term at `x`, flipped:                                         R23, R24, R25
  4. Case `hZ : ¬Z p q = 0`: cancel `Z p q`; `rw` closes the goal:                        R8
-/
theorem Z_mul_resid {V : Type} [Fintype V] (p q : V → ℝ) (x : V) :
    Z p q * resid p q x = max (p x - q x) 0 := by
  unfold resid
  by_cases hZ : Z p q = 0
  · -- WHY: Lean's `a / 0 = 0` makes `resid` total; the left side is `0`, so every positive part must be.
    rw [hZ, zero_mul]
    unfold Z at hZ
    rw [sum_eq_zero_iff_of_nonneg (fun y _ => le_max_right _ _)] at hZ
    exact (hZ x (mem_univ x)).symm
  · rw [mul_div_cancel₀ _ hZ]

/- SKELETON · specLaw_eq_target
  Prove the milestones first; this proof only chains them.
  1. `intro x`.
  2. One `rw` with four theorems, each at its arguments:                                 R15
       specLaw_split    the goal becomes  min (p x) (q x) + (∑ x', q x' * (1 - accept p q x')) * resid p q x = p x
       rejection_mass   the goal becomes  min (p x) (q x) + Z p q * resid p q x = p x
       Z_mul_resid      the goal becomes  min (p x) (q x) + max (p x - q x) 0 = p x
       min_add_excess   `rw` closes `p x = p x`
-/
-- BEGIN SPEC
theorem specLaw_eq_target {V : Type} [Fintype V] [DecidableEq V] (p q : V → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    ∀ x, specLaw p q x = p x :=
-- END SPEC
  by
    intro x
    rw [specLaw_split p q x hp hq, rejection_mass p q hp hq hp1 hq1, Z_mul_resid, min_add_excess]

/- SKELETON · acceptance_rate
  Use q_mul_accept.
  1. The accepted mass at every token, as in rejection_mass:                             R18
       h1 : ∀ y, q y * accept p q y = min (p y) (q y)
  2. `min` through `|·|`. Write `have h2 : … := by`, then `intro y`, two library
     equations about `p y` and `q y`, and finish with `linarith`:                          R26, R21
       h2 : ∀ y, min (p y) (q y) = (p y + q y - |p y - q y|) / 2
  3. Rewrite every term with h1, then h2, in one `simp only`:                             R19
       the goal becomes  ∑ x, (p x + q x - |p x - q x|) / 2 = 1 - 1 / 2 * ∑ y, |p y - q y|
  4. Pull out the `/ 2`, split the sum twice, then `rw [hp1, hq1]`:                       R27, R20, R12
       the goal becomes  (1 + 1 - ∑ x, |p x - q x|) / 2 = 1 - 1 / 2 * ∑ y, |p y - q y|
  5. `ring` closes it (each sum is one unknown to `ring`).
-/
-- BEGIN SPEC
theorem acceptance_rate {V : Type} [Fintype V] (p q : V → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    ∑ y, q y * accept p q y = 1 - (1 / 2) * ∑ y, |p y - q y| :=
-- END SPEC
  by
    have h1 : ∀ y, q y * accept p q y = min (p y) (q y) := fun y => q_mul_accept p q y (hp y) (hq y)
    have h2 : ∀ y, min (p y) (q y) = (p y + q y - |p y - q y|) / 2 := by
      intro y
      have e1 := max_sub_min_eq_abs' (p y) (q y)
      have e2 := min_add_max (p y) (q y)
      linarith
    simp only [h1, h2]
    rw [← sum_div, sum_sub_distrib, sum_add_distrib, hp1, hq1]
    ring

end H161

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Follow the mass. The draft offers `x` and keeps it with mass `q x * accept p q x = min (p x) (q x)`, also
    when `q x = 0` (both sides are `0`). Every token together is rejected with mass
    `∑ x', q x' * (1 - accept p q x') = 1 - ∑ min (p y) (q y)`, and that is `Z p q`, because
    `min a b + max (a - b) 0 = a` and `∑ p = 1`. So `specLaw p q x = min (p x) (q x) + Z p q * resid p q x`, and
    `Z p q * resid p q x = max (p x - q x) 0`: when `Z p q = 0` every positive part is `0`, and Lean's `a / 0 = 0`
    makes the left side `0` too. The acceptance rate is `∑ min (p y) (q y)`, and `min a b = (a + b - |a - b|) / 2`.
H2. Accepted mass: `unfold accept`, split `0 ≤ q x` with `.eq_or_lt`, then `zero_mul`, `min_eq_right`
    (`q x = 0`) or `mul_min_of_nonneg`, `mul_one`, `mul_div_cancel₀`, `min_comm` (`q x > 0`). The identity:
    `le_total` with `min_eq_left/right`, `max_eq_left/right`. The split: `simp only [mul_add, mul_ite, mul_one,
    mul_zero]`, then `Finset.sum_add_distrib`, `Finset.sum_ite_eq'`, `if_pos`, `Finset.sum_mul`. Rejected
    mass: `simp only [min_add_excess]` under the sum and `linarith`. `Z p q = 0`: `by_cases`, then
    `Finset.sum_eq_zero_iff_of_nonneg`. Acceptance rate: `max_sub_min_eq_abs'` and `min_add_max`.
H3. q_mul_accept: `unfold accept; rcases hqx.eq_or_lt with h0 | hpos`, then
    `rw [← h0, zero_mul, min_eq_right hpx]` and
    `rw [mul_min_of_nonneg _ _ hqx, mul_one, mul_div_cancel₀ _ hpos.ne', min_comm]`.
    specLaw_split: `rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ x), q_mul_accept p q x (hp x) (hq x),
    sum_mul]` after the `simp only`. rejection_mass: `h2` by `unfold Z; rw [← sum_add_distrib];
    simp only [min_add_excess]; exact hp1`. Z_mul_resid, case `Z p q = 0`:
    `rw [sum_eq_zero_iff_of_nonneg (fun y _ => le_max_right _ _)] at hZ; exact (hZ x (mem_univ x)).symm`.
    Main: `rw [specLaw_split p q x hp hq, rejection_mass p q hp hq hp1 hq1, Z_mul_resid, min_add_excess]`.
    Rate: `simp only [h1, h2]; rw [← sum_div, sum_sub_distrib, sum_add_distrib, hp1, hq1]; ring`.
-/
