/- M285 | Bond price, yield and Macaulay duration | 15-20 min | fixed income, bond price, yield, Macaulay duration, HasDerivAt, quotient rule, HasDerivAt.fun_sum, congr_deriv, rcases on ℕ, field_simp, StrictAntiOn, Finset.sum_lt_sum, gcongr, mathlib
GOAL
  A bond pays the cash flow `c t` at each whole period `t = 0, 1, …, T`. At the yield `y` (the
  per-period discount rate, `-1 < y`) its price is `P(y) = ∑ₜ c t / (1 + y)ᵗ`, and its Macaulay
  duration `D(y) = (∑ₜ t · c t / (1 + y)ᵗ) / P(y)` is (for nonnegative cash flows) the
  price-weighted average time of its cash flows. Prove (a) the price's sensitivity to the yield, `P'(y) = -D(y) · P(y) / (1 + y)` (when
  `P(y) ≠ 0`), and (b) if no cash flow is negative and one paid at a time `1 ≤ t ≤ T` is positive,
  then the price strictly falls as the yield rises, on all of `(-1, ∞)`.

GUIDE
  Entries R1–R21: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M285

/- MODEL: a fixed-coupon bond (the bond rules of topic 18).
  · Time is a whole number of periods `t : ℕ`. The bond pays `c t` at time `t` for
    `t = 0, 1, …, T`; values of `c` beyond `T` are ignored. Cash flows are real numbers of any
    sign unless a hypothesis says otherwise. No floats.
  · The yield `y` is a real rate per period with `-1 < y`, so `1 + y > 0`. Discounting is
    compound: a payment at time `t` is worth `c t / (1 + y) ^ t` today.
  · `bondPrice T c y` is the sum of the discounted cash flows. `duration T c y` (Macaulay) is the
    sum of the payment times `t`, each weighted by its discounted cash flow, over the price. For
    nonnegative cash flows that is an average of the times; with mixed signs some weights are
    negative and `D` can fall outside `[0, T]`.
  · `bondPrice T c` (without `y`) is the price as a function of the yield, `ℝ → ℝ`.
-/

-- BEGIN SPEC
/-- The price at yield `y` of a bond paying `c t` at each time `t = 0, …, T`. -/
noncomputable def bondPrice (T : ℕ) (c : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ t ∈ Finset.range (T + 1), c t / (1 + y) ^ t

/-- Macaulay duration: the payment times, weighted by discounted cash flow, over the price. -/
noncomputable def duration (T : ℕ) (c : ℕ → ℝ) (y : ℝ) : ℝ :=
  (∑ t ∈ Finset.range (T + 1), t * c t / (1 + y) ^ t) / bondPrice T c y
-- END SPEC

/- SKELETON · bondPrice_hasDerivAt   (replace `sorry` with `by`, then these steps)
  1. The base is not zero:                                                     have, linarith
       h1 : 1 + y ≠ 0
  2. The derivative of one cash-flow term, for every `t` in the sum:
       hterm : ∀ t ∈ Finset.range (T + 1),
         HasDerivAt (fun x => c t / (1 + x) ^ t) (-(t * c t / (1 + y) ^ t) / (1 + y)) y
     proof, after `intro t _`:
     a. Build the quotient-rule fact `h` for `c t / (1 + x) ^ t`, innermost piece first:
          `x` (R2), `1 + x` (R3), `(1 + x) ^ t` (R4), then the constant `c t` (R1) over
          it (R5), with `(1 + y) ^ t ≠ 0` from `h1` (R6):                     R2 → R3 → R4, R1, R5, R6
        Checkpoint: the context then has `h : HasDerivAt (fun y => c t / (1 + y) ^ t)
          ((0 * (1 + y) ^ t - c t * (↑t * (1 + y) ^ (t - 1) * 1)) / ((1 + y) ^ t) ^ 2) y`.
     b. Keep `h`'s function, trade its derivative for yours:                         R7
        Checkpoint: the goal is then
          `(0 * (1 + y) ^ t - c t * (↑t * (1 + y) ^ (t - 1) * 1)) / ((1 + y) ^ t) ^ 2 =
            -(↑t * c t / (1 + y) ^ t) / (1 + y)`.
     c. Split `t = 0` from `t = n + 1` (R8). goals: `simp`; `simp [pow_succ]` (R9), then
        `field_simp` (R10).
        Checkpoint: without the split, `simp` then `field_simp` stops at
          `-(c t * ↑t * (1 + y) * (1 + y) ^ (t - 1)) = -(c t * ↑t * (1 + y) ^ t)`.
  3. Add up the term derivatives (R11), and trade the sum for the spec's derivative (R7):
     Checkpoint: the goal is then
       `∑ i ∈ Finset.range (T + 1), -(↑i * c i / (1 + y) ^ i) / (1 + y) =
         -duration T c y * bondPrice T c y / (1 + y)`.
  4. One `rw` chain: `duration`, then R12, R13 (with `hP`), R14 right to left, R15.
     Checkpoint: after `rw [duration, neg_mul, div_mul_cancel₀ _ hP]` the goal is
       `∑ i ∈ Finset.range (T + 1), -(↑i * c i / (1 + y) ^ i) / (1 + y) =
         (-∑ t ∈ Finset.range (T + 1), ↑t * c t / (1 + y) ^ t) / (1 + y)`.
-/
-- BEGIN SPEC
theorem bondPrice_hasDerivAt (T : ℕ) (c : ℕ → ℝ) (y : ℝ) (hy : -1 < y)
    (hP : bondPrice T c y ≠ 0) :
    HasDerivAt (bondPrice T c) (-duration T c y * bondPrice T c y / (1 + y)) y :=
-- END SPEC
  by
    have h1 : 1 + y ≠ 0 := by linarith
    have hterm : ∀ t ∈ Finset.range (T + 1),
        HasDerivAt (fun x => c t / (1 + x) ^ t) (-(t * c t / (1 + y) ^ t) / (1 + y)) y := by
      intro t _
      have h := (hasDerivAt_const y (c t)).fun_div (((hasDerivAt_id' y).const_add 1).fun_pow t)
        (pow_ne_zero t h1)
      apply h.congr_deriv
      -- WHY: `t - 1` is natural subtraction, so `(1 + y) ^ (t - 1) * (1 + y) = (1 + y) ^ t`
      -- fails at `t = 0`; there the factor `↑0` kills the term instead.
      rcases t with _ | n
      · simp
      · simp [pow_succ]
        field_simp
    apply (HasDerivAt.fun_sum hterm).congr_deriv
    -- WHY: `-duration T c y * bondPrice T c y` is `(-duration T c y) * …`: move the `-` out first.
    rw [duration, neg_mul, div_mul_cancel₀ _ hP, ← Finset.sum_div, Finset.sum_neg_distrib]

/- SKELETON · bondPrice_strictAntiOn   (replace `sorry` with `by`, then these steps)
  1. Take two yields `a < b` in `(-1, ∞)`:                                            R16
     Checkpoint: the goal is then `bondPrice T c b < bondPrice T c a`.
  2. Read `ha` as `-1 < a`, add `ha' : 0 < 1 + a` (have, linarith), and name the
     positive cash flow: `obtain ⟨t₀, ht1, htT, hct⟩ := hpos`.                         R17
  3. `unfold bondPrice`, then compare the two sums term by term:                       R18
     Checkpoint: the goals are then
       `∀ i ∈ Finset.range (T + 1), c i / (1 + b) ^ i ≤ c i / (1 + a) ^ i` and
       `∃ i ∈ Finset.range (T + 1), c i / (1 + b) ^ i < c i / (1 + a) ^ i`.
  4. First goal, after `intro t _`: `gcongr` (R19) leaves only `0 ≤ c t`; finish with `hc t`.
     Checkpoint: without `ha'`, `gcongr` also leaves `0 < (1 + a) ^ t` and `0 ≤ 1 + a`.
  5. Second goal: `refine ⟨t₀, ?_, ?_⟩`. goals: `rw [Finset.mem_range]` (R20), then `omega`
     (R21); `gcongr` (R19), which finds `hct`, `ha'`, `hab` and `ht1` in the context.
-/
-- BEGIN SPEC
theorem bondPrice_strictAntiOn (T : ℕ) (c : ℕ → ℝ) (hc : ∀ t, 0 ≤ c t)
    (hpos : ∃ t, 1 ≤ t ∧ t ≤ T ∧ 0 < c t) :
    StrictAntiOn (bondPrice T c) (Set.Ioi (-1)) :=
-- END SPEC
  by
    intro a ha b hb hab
    rw [Set.mem_Ioi] at ha
    -- WHY: `gcongr` needs `0 < 1 + a` as a hypothesis; it does not derive it from `-1 < a`.
    have ha' : 0 < 1 + a := by linarith
    obtain ⟨t₀, ht1, htT, hct⟩ := hpos
    unfold bondPrice
    apply Finset.sum_lt_sum
    · intro t _
      gcongr
      exact hc t
    · refine ⟨t₀, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · gcongr

end M285

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (a) is the sum rule applied to the quotient rule, plus algebra: differentiate one term
    `c t / (1 + x) ^ t`, then add. The `t - 1` in the power rule is natural-number subtraction,
    so `t = 0` needs its own case. (b) needs no derivative: compare the two sums term by term.
H2. (a): R2 → R3 → R4 build `(1 + x) ^ t`, R1 and R5 put `c t` over it, R7 swaps the
    derivative, R8 splits `t`, R9 and R10 finish. R11 and R7 sum the terms; R12–R15 rewrite.
    (b): R16, R17, then R18 gives two goals; R19 handles both inequalities, R20 and R21 the index.
H3. (a) term: `(hasDerivAt_const y (c t)).fun_div (((hasDerivAt_id' y).const_add 1).fun_pow t)
    (pow_ne_zero t h1)`, then `apply h.congr_deriv`, `rcases t with _ | n`.
    Sum: `apply (HasDerivAt.fun_sum hterm).congr_deriv`, then
    `rw [duration, neg_mul, div_mul_cancel₀ _ hP, ← Finset.sum_div, Finset.sum_neg_distrib]`.
    (b): `intro a ha b hb hab`, `unfold bondPrice`, `apply Finset.sum_lt_sum`.
-/
