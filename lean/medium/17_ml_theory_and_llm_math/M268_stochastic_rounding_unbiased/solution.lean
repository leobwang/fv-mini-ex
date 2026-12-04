/- M268 | Stochastic rounding is unbiased | 10-15 min | stochastic rounding, ProbabilityTheory.bernoulliMeasure, integral_bernoulliMeasure, Int.fract, Measure.map, integral_map, integral_const_mul, mathlib
GOAL
  Over ℝ (reals, never floats): `bernoulliMeasure a b p` is the law giving `a` with probability `p` and `b`
  otherwise. `SR x` rounds `x` up to `⌊x⌋ + 1` with probability `Int.fract x = x - ⌊x⌋`, else down to `⌊x⌋`.
  Prove: `SR x` is a probability measure; its mean `∫ z, z ∂(SR x)` is `x`; its variance
  `∫ z, (z - x) ^ 2 ∂(SR x)` is `Int.fract x * (1 - Int.fract x) ≤ 1 / 4`; and on a grid of step `s > 0`,
  `SRs s x` (the law of `s * z` for `z` drawn from `SR (x / s)`) also has mean `x`.

GUIDE
  Entries R1–R11: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open MeasureTheory ProbabilityTheory

namespace M268

-- BEGIN SPEC
noncomputable def SR (x : ℝ) : Measure ℝ :=
  bernoulliMeasure ((⌊x⌋ : ℝ) + 1) (⌊x⌋ : ℝ) ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

noncomputable def SRs (s x : ℝ) : Measure ℝ :=
  (SR (x / s)).map (fun z => s * z)
-- END SPEC

/- SKELETON · sr_is_probability
  1. Expose the body of `SR`, a `bernoulliMeasure`:                                     R1
  2. Every `bernoulliMeasure` is already registered as a probability measure;
     ask Lean to find that fact (on `SR x` itself it fails: instance search
     does not unfold `SR`, so step 1 comes first):                                       R2
-/
-- BEGIN SPEC
theorem sr_is_probability (x : ℝ) : IsProbabilityMeasure (SR x) :=
-- END SPEC
  by
    unfold SR
    infer_instance

/- SKELETON · sr_unbiased
  1. Expose the body of `SR`:                                                            R1
  2. Integral against the two-point law → the weighted sum of the two values:           R3
  3. `•` → `*`, and the probability `↑⟨Int.fract x, ⋯⟩` → `Int.fract x`
     (without this step, step 4's `rw` fails: inside `⟨Int.fract x, ⋯⟩` the
     proof `⋯` mentions `Int.fract x` too, so it cannot be rewritten alone):              R4
  4. Write `Int.fract x` as `x - ↑⌊x⌋` (`ring` fails before this step: it treats
     `Int.fract x` and `⌊x⌋` as unrelated unknowns):                                     R5
  5. What is left is a ring identity; `ring` closes it.                                 ring
-/
-- BEGIN SPEC
theorem sr_unbiased (x : ℝ) : ∫ z, z ∂(SR x) = x :=
-- END SPEC
  by
    unfold SR
    rw [integral_bernoulliMeasure]
    simp only [smul_eq_mul]
    -- WHY: `Int.fract x` and `⌊x⌋` are unrelated atoms for `ring` until `fract` is unfolded.
    rw [Int.fract]
    ring

/- SKELETON · sr_variance
  1. Split the conjunction:                                                     constructor
  2. First goal: steps 1–4 of `sr_unbiased`, with `(z - x) ^ 2` in place of `z`,
     then `ring` closes it:                                                 R1, R3, R4, R5
  3. Second goal `Int.fract x * (1 - Int.fract x) ≤ 1 / 4`: it says
     `0 ≤ (Int.fract x - 1 / 2) ^ 2`. Plain `nlinarith` fails; hand it that square:    R6
-/
-- BEGIN SPEC
theorem sr_variance (x : ℝ) :
    ∫ z, (z - x) ^ 2 ∂(SR x) = Int.fract x * (1 - Int.fract x) ∧
      Int.fract x * (1 - Int.fract x) ≤ 1 / 4 :=
-- END SPEC
  by
    constructor
    · unfold SR
      rw [integral_bernoulliMeasure]
      simp only [smul_eq_mul]
      rw [Int.fract]
      ring
    · -- WHY: `t * (1 - t) ≤ 1 / 4` is `0 ≤ (t - 1 / 2) ^ 2`; `nlinarith` does not find that square alone.
      nlinarith [sq_nonneg (Int.fract x - 1 / 2)]

/- SKELETON · srs_unbiased
  Use the theorems above (`sr_unbiased`, Part 2).
  1. Expose the body of `SRs`, a pushforward `Measure.map`:                              R1
  2. Integral against a pushforward → integral of the composed function;
     both measurability side goals by `fun_prop`:                                    R7, R8
     (Lean renames the bound variable to `x`, so the goal reads
     `∫ (x : ℝ), s * x ∂SR (x / s)`: the inner `x` is the integration variable)
  3. Pull the constant `s` out of the integral:                                          R9
  4. Rewrite the remaining integral with `sr_unbiased`:                                 R10
  5. `s * (x / s) = x` holds only for `s ≠ 0`: get it from `hs` with `.ne'`,
     then `exact` the cancellation lemma:                                               R11
-/
-- BEGIN SPEC
theorem srs_unbiased (s x : ℝ) (hs : 0 < s) : ∫ z, z ∂(SRs s x) = x :=
-- END SPEC
  by
    unfold SRs
    rw [integral_map (by fun_prop) (by fun_prop)]
    rw [integral_const_mul]
    rw [sr_unbiased]
    exact mul_div_cancel₀ x hs.ne'

end M268

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Look at what `SR` unfolds to: a two-point law. Mathlib has a formula for any integral against
    `bernoulliMeasure`, and an instance saying it is a probability measure. Look at how `Int.fract`
    is defined. For `SRs`, look at what a pushforward `Measure.map` does to an integral.
H2. Parts 1–3: after unfolding (R1), `integral_bernoulliMeasure` (R3) turns each integral into
    `p • f a + (1 - p) • f b`; once `•` is `*` (R4) and `Int.fract` is written in terms of `⌊x⌋` (R5),
    the rest is ring arithmetic. The `≤ 1 / 4` is "a square is nonnegative", centred at `1 / 2` (R6).
    Part 4: change of variables (`integral_map`, R7), pull the constant out (`integral_const_mul`, R9),
    reuse Part 2 at `x / s` (R10), and cancel `s * (x / s)` using `s ≠ 0` (R11).
H3. Mean and variance: `simp only [smul_eq_mul]` must come before `rw [Int.fract]` (R4 before R5).
    `≤ 1 / 4`: `nlinarith [sq_nonneg (Int.fract x - 1 / 2)]` (R6).
    Grid: `rw [integral_map (by fun_prop) (by fun_prop)]` (R7, R8).
-/
