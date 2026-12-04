/- E181 | Bid-ask bounce on a 32-outcome model | 3 min | Roll model, uniform expectation, Fintype sums, Fintype.sum_prod_type, Fintype.sum_bool, simp, ring, mathlib
GOAL
  Roll's model of the bid-ask bounce, three trades, on a finite sample space (probability model (a):
  every outcome equally likely). An outcome `ω = ((q₀, q₁, q₂), (u₁, u₂)) : Ω` holds the trade signs
  `qₜ : Bool` (`true` = a buy, filled at the ask) and the efficient-price shocks `uₜ : Bool`
  (`true` = up); `sgn b` is `1` for `true` and `-1` for `false`. With spread `s` and shock size `σ`
  (reals, not floats), the efficient price starts at 0 and moves by `σ * sgn uₜ`, and trade `t` prints
  at efficient price + `s / 2 * sgn qₜ`: `p0`, `p1`, `p2`. The price changes are `dp1 = p1 - p0` and
  `dp2 = p2 - p1`, and `E f = 1/32 * ∑ ω, f ω` is the average over all 32 outcomes. Prove
  `E dp1 = 0`, `E dp2 = 0` and `E (dp1 * dp2) = -s^2/4`. With zero means, the last one is the
  covariance: the bounce alone makes consecutive price changes negatively correlated.

GUIDE
  Entries R1–R7: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E181

-- BEGIN SPEC
-- An outcome `((q₀, q₁, q₂), (u₁, u₂))`: three trade signs, then two efficient-price shocks.
abbrev Ω := (Bool × Bool × Bool) × (Bool × Bool)

-- `true ↦ 1` (a buy, or an up shock), `false ↦ -1` (a sell, or a down shock).
noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

-- Trade prices: efficient price (0, then the running sum of the shocks) + half-spread × trade sign.
-- `ω.1.1 = q₀`, `ω.1.2.1 = q₁`, `ω.1.2.2 = q₂`, `ω.2.1 = u₁`, `ω.2.2 = u₂`.
noncomputable def p0 (s : ℝ) (ω : Ω) : ℝ := s / 2 * sgn ω.1.1
noncomputable def p1 (s σ : ℝ) (ω : Ω) : ℝ := σ * sgn ω.2.1 + s / 2 * sgn ω.1.2.1
noncomputable def p2 (s σ : ℝ) (ω : Ω) : ℝ := σ * sgn ω.2.1 + σ * sgn ω.2.2 + s / 2 * sgn ω.1.2.2

-- Consecutive price changes.
noncomputable def dp1 (s σ : ℝ) (ω : Ω) : ℝ := p1 s σ ω - p0 s ω
noncomputable def dp2 (s σ : ℝ) (ω : Ω) : ℝ := p2 s σ ω - p1 s σ ω

-- Expectation under the uniform law on the 32 outcomes.
noncomputable def E (f : Ω → ℝ) : ℝ := 1 / 32 * ∑ ω, f ω
-- END SPEC

/- SKELETON · roll_means
  1. Split the two equations:                                               refine ⟨?_, ?_⟩
  2. In each goal, one `simp` call with the names it must unfold and the
     product lemma: unfold `E` and the prices, expand the sum over all
     32 outcomes, evaluate `sgn` on each concrete sign                      R4, R1 → R3 (R2), R6, R5
     Checkpoint: the goal is then a linear equation in `s` and `σ`, with
     no `∑` and no `if` left.
  3. Close the arithmetic:                                                  R7
-/
-- BEGIN SPEC
theorem roll_means (s σ : ℝ) : E (dp1 s σ) = 0 ∧ E (dp2 s σ) = 0 :=
-- END SPEC
  by
    -- WHY: without `Fintype.sum_prod_type`, `simp` cannot split the sum over the product `Ω`.
    refine ⟨?_, ?_⟩ <;> simp [E, dp1, dp2, p0, p1, p2, sgn, Fintype.sum_prod_type] <;> ring

/- SKELETON · roll_bounce_finite
  1. The same `simp` call as in `roll_means` (now with all five price
     names), which turns the average into 32 explicit products             R4, R1 → R3 (R2), R6, R5
     Checkpoint: `32⁻¹ * (…) = -s ^ 2 / 4`, with no `∑` and no `if` left.
  2. Close the arithmetic:                                                  R7
-/
-- BEGIN SPEC
theorem roll_bounce_finite (s σ : ℝ) : E (fun ω => dp1 s σ ω * dp2 s σ ω) = -s ^ 2 / 4 :=
-- END SPEC
  by
    simp [E, dp1, dp2, p0, p1, p2, sgn, Fintype.sum_prod_type]
    ring

end E181

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `Ω` has only 32 elements, so the averages are finite sums you can write out and add up. The
    sum is over pairs of tuples, and `simp` expands it only when you give it the lemma for sums
    over a product type.
H2. `simp` with the definitions (`E`, `dp1`, `dp2`, `p0`, `p1`, `p2`, `sgn`) and
    `Fintype.sum_prod_type` (R3) leaves a polynomial identity in `s` and `σ`; `ring` (R7) closes it.
    Without `Fintype.sum_prod_type` the goal keeps a `∑ x, …` (W2).
H3. `simp [E, dp1, dp2, p0, p1, p2, sgn, Fintype.sum_prod_type]` then `ring`; for `roll_means`,
    do that after `refine ⟨?_, ?_⟩` in both goals (`<;>`).
-/
