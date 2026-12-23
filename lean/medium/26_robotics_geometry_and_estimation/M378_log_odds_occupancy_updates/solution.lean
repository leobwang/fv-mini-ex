/- M378 | Log-odds occupancy updates commute and equal the batch posterior | 15-20 min | occupancy grid, Bayes, Real.log, Finset.prod, List.foldl, List.Perm, RightCommutative, induction, mathlib
GOAL
  A robot maps one grid cell, which is occupied or free. The prior probability of "occupied" is `π`, with
  `0 < π < 1`. It takes `n` measurements, conditionally independent given the cell state: `a i > 0` is the
  probability of measurement `i` if the cell is occupied, `b i > 0` if it is free. Bayes' rule then gives
  the batch posterior `post π a b`. The log-odds of a probability `p` is `logit p = log (p / (1 - p))`.
  `upd` adds the log-likelihood ratio of one measurement `(a i, b i)` to the current log-odds. Prove that
  (1) `logit (post π a b)` is `logit π` plus the sum of all the log-likelihood ratios; (2) starting from
  `logit π` and applying `upd` to the measurements one by one, in ANY order `l`, gives that same value;
  (3) order matters once a map clamps its log-odds to `[-2, 2]` after every step: `clampUpd` is not
  right-commutative (`f (f s x) y = f (f s y) x` fails for some `s`, `x`, `y`). OctoMap, a widely used 3D
  occupancy-mapping library, clamps in this way, with other bounds.
  Numbers are exact reals, not floats. Other cells and the sensor model behind `a`, `b` are left out.

GUIDE
  Entries R1–R22: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M378

-- BEGIN SPEC
/-- Log-odds of a probability `p`. -/
noncomputable def logit (p : ℝ) : ℝ := Real.log (p / (1 - p))

/-- Batch posterior P(occupied | all measurements), by Bayes' rule from the prior `π`. -/
noncomputable def post {n : ℕ} (π : ℝ) (a b : Fin n → ℝ) : ℝ :=
  (π * ∏ i, a i) / (π * ∏ i, a i + (1 - π) * ∏ i, b i)

/-- One log-odds update with a measurement `m = (P(z | occupied), P(z | free))`. -/
noncomputable def upd (s : ℝ) (m : ℝ × ℝ) : ℝ := s + Real.log (m.1 / m.2)

/-- Add the increment `d`, then clamp the result to `[-2, 2]`. -/
noncomputable def clampUpd (s d : ℝ) : ℝ := max (-2) (min 2 (s + d))
-- END SPEC

/- SKELETON · logit_post
  1. Collect the signs. `S` is short for the denominator in `post`:          R1
       hA : 0 < ∏ i, a i     and the same `hB` for `b`                       R2, R2
       hS : 0 < π * ∏ i, a i + (1 - π) * ∏ i, b i                            R3
  2. The posterior odds are the prior odds times the likelihood ratios:      R1
       h : post π a b / (1 - post π a b) = π / (1 - π) * ∏ i, a i / b i
       proof: split the product of quotients, unfold `post`                  R4, R5
              write `1 - _ / S` as one fraction over `S`                     R6 with hS.ne'
              its numerator is now `S - π * ∏ i, a i`; cancel                R7
              what is left is an identity of fractions                       R8
  3. The factors of the last product, and the product, are positive:         R1
       hr : ∀ i, 0 < a i / b i                                               R9
       hR : 0 < ∏ i, a i / b i                                               R2
  4. Unfold `logit`, substitute `h`; the left side is now
       Real.log (π / (1 - π) * ∏ i, a i / b i)                               R5, rw [h]
  5. log of a product of two → a sum; then log of the `∏` → a `∑`:           R10 → R11
-/
-- BEGIN SPEC
theorem logit_post {n : ℕ} (π : ℝ) (a b : Fin n → ℝ) (hπ0 : 0 < π) (hπ1 : π < 1)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    logit (post π a b) = logit π + ∑ i, Real.log (a i / b i) :=
-- END SPEC
  by
    have hA : 0 < ∏ i, a i := Finset.prod_pos fun i _ => ha i
    have hB : 0 < ∏ i, b i := Finset.prod_pos fun i _ => hb i
    have hS : 0 < π * ∏ i, a i + (1 - π) * ∏ i, b i := by positivity
    have h : post π a b / (1 - post π a b) = π / (1 - π) * ∏ i, a i / b i := by
      rw [Finset.prod_div_distrib]
      simp only [post]
      rw [one_sub_div hS.ne', add_sub_cancel_left]
      field_simp
    have hr : ∀ i, 0 < a i / b i := fun i => div_pos (ha i) (hb i)
    have hR : 0 < ∏ i, a i / b i := Finset.prod_pos fun i _ => hr i
    simp only [logit]
    rw [h, Real.log_mul (by positivity) hR.ne', Real.log_prod fun i _ => (hr i).ne']

/- SKELETON · foldl_upd
  1. Two updates can be swapped:                                             R1, R12
       hc : RightCommutative upd           proof of the equation: R5 → R13
  2. Folding `upd` over a list of measurements, in the listed order, adds up
     the log ratios. State it for every length, data and start value `s`:    R1
       hf : ∀ (m : ℕ) (c d : Fin m → ℝ) (s : ℝ),
              (List.ofFn fun i => (c i, d i)).foldl upd s = s + ∑ i, Real.log (c i / d i)
       proof: `intro m` only, then induction on `m`                          R14
         zero: `intro c d s`, an empty list and an empty sum                 R15
         succ: `intro c d s`, take the first measurement off the list        R16 → R17
               use `ih`, take the first term off the sum                     rw [ih], R18
               unfold `upd`, finish                                          R5 → R13
  3. Replace the order `l` by the listed order (this uses `hc`); now the goal is
       List.foldl upd (logit π) (List.ofFn fun i => (a i, b i)) = logit (post π a b)
                                                                             R19
  4. Both sides become `logit π + ∑ i, Real.log (a i / b i)`:                rw [hf], rw with logit_post
-/
-- BEGIN SPEC
theorem foldl_upd {n : ℕ} (π : ℝ) (a b : Fin n → ℝ) (hπ0 : 0 < π) (hπ1 : π < 1)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (l : List (ℝ × ℝ)) (hl : l.Perm (List.ofFn fun i => (a i, b i))) :
    l.foldl upd (logit π) = logit (post π a b) :=
-- END SPEC
  by
    have hc : RightCommutative upd := ⟨fun s x y => by simp only [upd]; ring⟩
    -- WHY: `c d s` stay under `∀`: the tail of the list has other data and another start value
    have hf : ∀ (m : ℕ) (c d : Fin m → ℝ) (s : ℝ),
        (List.ofFn fun i => (c i, d i)).foldl upd s = s + ∑ i, Real.log (c i / d i) := by
      intro m
      induction m with
      | zero =>
        intro c d s
        simp
      | succ m ih =>
        intro c d s
        rw [List.ofFn_succ, List.foldl_cons, ih, Fin.sum_univ_succ]
        simp only [upd]
        ring
    rw [hl.foldl_eq, hf, logit_post π a b hπ0 hπ1 ha hb]

/- SKELETON · clampUpd_not_comm
  1. Assume that `clampUpd` is right-commutative:                            R20
  2. Find a start value and two increments, `x` and `y`, whose order matters: one order must
     hit a bound of `[-2, 2]` that the other order does not. Specialize:     R1, R21
       h1 : clampUpd (clampUpd s x) y = clampUpd (clampUpd s y) x      with your numbers
  3. Unfold `clampUpd` in `h1`, then evaluate; `h1` is false:                R5 (`at h1`), R22
-/
-- BEGIN SPEC
theorem clampUpd_not_comm : ¬ RightCommutative clampUpd :=
-- END SPEC
  by
    intro h
    have h1 := h.right_comm 0 3 (-3)
    simp only [clampUpd] at h1
    norm_num at h1

end M378

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) Work with the odds `p / (1 - p)` first and take the log last: the denominator of `post` cancels in
    the odds (R6–R8). (2) A fold does not care about order if `upd` is right-commutative (R12, R19), so only
    the listed order is left, and that is an induction. (3) Push the log-odds against the upper bound and
    back down, then do it in the other order.
H2. (1) `h` in the SKELETON: R4, R5, R6, R7, R8; then `rw [h]` and R10, R11, whose `≠ 0` side conditions are
    `.ne'` of positive facts. (2) `rw [hl.foldl_eq]` finds `hc` in the context by itself. In `hf`, `c`, `d`
    and `s` must still be under `∀` when the induction starts. (3) Start at `0` with increments `3` and `-3`.
H3. (1) `h`: `rw [Finset.prod_div_distrib]; simp only [post]; rw [one_sub_div hS.ne', add_sub_cancel_left];
    field_simp`. End: `rw [Real.log_mul (by positivity) hR.ne', Real.log_prod fun i _ => (hr i).ne']`.
    (2) succ: `rw [List.ofFn_succ, List.foldl_cons, ih, Fin.sum_univ_succ]; simp only [upd]; ring`.
    End: `rw [hl.foldl_eq, hf, logit_post π a b hπ0 hπ1 ha hb]`.
    (3) `have h1 := h.right_comm 0 3 (-3)`: one side is `-1`, the other is `1`.
-/
