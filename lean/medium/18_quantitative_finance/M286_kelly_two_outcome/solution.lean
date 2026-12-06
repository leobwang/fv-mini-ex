/- M286 | The Kelly criterion for a two-outcome bet | 20 min | Kelly criterion, log-optimal betting, Real.log, log x ≤ x - 1, Real.log_div, field_simp, positivity, weighted bounds, linarith, nlinarith, mathlib
GOAL
  A bettor stakes the fraction `f` of their wealth (`0 ≤ f < 1`) on a bet that wins with
  probability `p` (`0 < p < 1`) and pays net odds `b > 0`: a win multiplies wealth by `1 + b * f`,
  a loss by `1 - f`. The expected log growth per round is
  `growth p b f = p * log (1 + b * f) + (1 - p) * log (1 - f)`, and the Kelly fraction is
  `f* = kellyFrac p b = p - (1 - p) / b`. With an edge (`1 - p < p * b`) prove that `0 < f* < 1`,
  that `f*` is the unique best fraction (`growth p b f < growth p b f*` for every other `f`), and
  that its growth is positive. Without an edge (`p * b ≤ 1 - p`) prove that not betting is best.

GUIDE
  Entries R1–R19: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M286

/- MODEL: repeated proportional betting (the frozen betting rules of topic 18).
  · Each round is one bet with two outcomes: it wins with probability `p`, `0 < p < 1`, and loses
    with probability `1 - p`. Rounds are independent and identical.
  · The net odds are `b > 0`: a stake of 1 returns `1 + b` on a win and 0 on a loss.
  · The bettor stakes the fraction `f` of current wealth, `0 ≤ f < 1`, so wealth is multiplied by
    `1 + b * f` on a win and by `1 - f` on a loss. Wealth stays positive.
  · The objective is the expected log of that factor, `growth p b f`: after many rounds, wealth
    grows like `exp (n * growth p b f)`, so a larger `growth` means faster growth.
  · The Kelly fraction is `kellyFrac p b = p - (1 - p) / b`. The bet has an edge when its expected
    net gain per unit staked, `p * b - (1 - p)`, is positive: `1 - p < p * b`.
  · Logs are natural logs (`Real.log`); every quantity is a real number, never a float.
-/

-- BEGIN SPEC
/-- Expected log growth per round when staking the fraction `f` of wealth on a bet that wins
with probability `p` at net odds `b`. -/
noncomputable def growth (p b f : ℝ) : ℝ :=
  p * Real.log (1 + b * f) + (1 - p) * Real.log (1 - f)

/-- The Kelly fraction `f* = p - (1 - p) / b`. -/
noncomputable def kellyFrac (p b : ℝ) : ℝ :=
  p - (1 - p) / b
-- END SPEC

/- SKELETON · kelly_frac_mem   (replace `sorry` with `by`, then these steps)
  1. The edge, divided by `b`:   hd : (1 - p) / b < p                                    R1
       Checkpoint: after `rw [div_lt_iff₀ hb]` the goal is `1 - p < p * b`.
  2. The subtracted term is positive:   hd0 : 0 < (1 - p) / b                    R2, R4
  3. Unfold the Kelly fraction:                                                          R3
       Checkpoint: the goal is then `0 < p - (1 - p) / b ∧ p - (1 - p) / b < 1`.
  4. Split the `∧`, then finish each half:                                  constructor, R4
-/
-- BEGIN SPEC
theorem kelly_frac_mem (p b : ℝ) (hp1 : p < 1) (hb : 0 < b) (hedge : 1 - p < p * b) :
    0 < kellyFrac p b ∧ kellyFrac p b < 1 :=
-- END SPEC
  by
    have hd : (1 - p) / b < p := by
      rw [div_lt_iff₀ hb]
      exact hedge
    have hd0 : 0 < (1 - p) / b := div_pos (by linarith) hb
    unfold kellyFrac
    constructor
    · linarith
    · linarith

/- SKELETON · kelly_optimal   (replace `sorry` with `by`, then these steps)
  Write f* for `kellyFrac p b`. The idea (Gibbs' inequality, as in M098): bound each log ratio
  `log (x / x*) ≤ x / x* - 1`, weight by `p` and `1 - p`; the weighted right-hand sides add up
  to exactly 0.
  1. Use the previous theorem:   hk0 : 0 < f*,  hk1 : f* < 1                              R5
     and   hq : 0 < 1 - p                                                                R4
  2. The two Kelly identities, each by R3, then R6, then `ring`:                      R3, R6
       h1 : 1 + b * kellyFrac p b = p * (1 + b)
       h2 : 1 - kellyFrac p b = (1 - p) * (1 + b) / b
       Checkpoint: in h1 after R6 the goal is `1 + (b * p - (1 - p)) = p * (1 + b)`.
  3. Both wealth factors are positive, at `f` and at f*:                              R7, R4
       hA : 0 < 1 + b * f,  hA' : 0 < 1 + b * kellyFrac p b
       hB : 0 < 1 - f,      hB' : 0 < 1 - kellyFrac p b
  4. The loss-factor ratio is not 1 (this is where `hf : f ≠ f*` is used):   R8, R9, R10, R4
       hne : (1 - f) / (1 - kellyFrac p b) ≠ 1
  5. The two log bounds, weak for the win ratio and strict for the loss ratio, then split
     each log of a quotient (`at g1`, `at g2`):                        R2, R11, R12, R13, R10
       Checkpoint: g2 is then `Real.log (1 - f) - Real.log (1 - kellyFrac p b) <
         (1 - f) / (1 - kellyFrac p b) - 1`.
  6. The weighted right-hand sides cancel:                               rw [h1, h2], R6, ring
       e : p * ((1 + b * f) / (1 + b * kellyFrac p b) - 1)
             + (1 - p) * ((1 - f) / (1 - kellyFrac p b) - 1) = 0
       Checkpoint: without `hq` in the context, R6 stops at
         `1 + b * f - p * (1 + b) + (1 - p) * (b * (1 - f) / (1 - p) - (1 + b)) = (1 + b) * 0`
         and `ring` fails.
  7. Unfold `growth`, then `linarith` with the weighted bounds `p * g1` and `(1 - p) * g2`:
                                                                           R3, R14, R15, R16
-/
-- BEGIN SPEC
theorem kelly_optimal (p b : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b)
    (hedge : 1 - p < p * b) (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f < 1) (hf : f ≠ kellyFrac p b) :
    growth p b f < growth p b (kellyFrac p b) :=
-- END SPEC
  by
    obtain ⟨hk0, hk1⟩ := kelly_frac_mem p b hp1 hb hedge
    have hq : 0 < 1 - p := by linarith
    -- WHY: at the Kelly fraction both wealth factors are products; `e` below needs this form.
    have h1 : 1 + b * kellyFrac p b = p * (1 + b) := by
      unfold kellyFrac
      field_simp
      ring
    have h2 : 1 - kellyFrac p b = (1 - p) * (1 + b) / b := by
      unfold kellyFrac
      field_simp
      ring
    have hA : 0 < 1 + b * f := by positivity
    have hA' : 0 < 1 + b * kellyFrac p b := by positivity
    have hB : 0 < 1 - f := by linarith
    have hB' : 0 < 1 - kellyFrac p b := by linarith
    have hne : (1 - f) / (1 - kellyFrac p b) ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq hB'.ne'] at h
      apply hf
      linarith
    have g1 := Real.log_le_sub_one_of_pos (div_pos hA hA')
    -- WHY: one strict bound gives a strict result; the loss ratio is the easy one to show `≠ 1`.
    have g2 := Real.log_lt_sub_one_of_pos (div_pos hB hB') hne
    rw [Real.log_div hA.ne' hA'.ne'] at g1
    rw [Real.log_div hB.ne' hB'.ne'] at g2
    -- WHY: `field_simp` clears the denominator `1 - p` only when `hq` is in the context.
    have e : p * ((1 + b * f) / (1 + b * kellyFrac p b) - 1)
        + (1 - p) * ((1 - f) / (1 - kellyFrac p b) - 1) = 0 := by
      rw [h1, h2]
      field_simp
      ring
    unfold growth
    linarith [mul_le_mul_of_nonneg_left g1 hp0.le, mul_lt_mul_of_pos_left g2 hq]

/- SKELETON · kelly_growth_pos   (replace `sorry` with `by`, then these steps)
  Not betting has growth 0, and f* ≠ 0 beats it.
  1. hk : 0 < kellyFrac p b, the first half of the first theorem (`(thm args).1`):     R5
  2. Use `kelly_optimal` at `f = 0`:                                                R10, R17
       Checkpoint: h is then `growth p b 0 < growth p b (kellyFrac p b)`.
  3. h0 : growth p b 0 = 0                                                              R18
  4. rw [h0] at h, then finish:                                                rw, exact h
-/
-- BEGIN SPEC
theorem kelly_growth_pos (p b : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b)
    (hedge : 1 - p < p * b) : 0 < growth p b (kellyFrac p b) :=
-- END SPEC
  by
    have hk := (kelly_frac_mem p b hp1 hb hedge).1
    have h := kelly_optimal p b hp0 hp1 hb hedge 0 le_rfl one_pos hk.ne
    have h0 : growth p b 0 = 0 := by simp [growth]
    rw [h0] at h
    exact h

/- SKELETON · no_edge_no_bet   (replace `sorry` with `by`, then these steps)
  Without an edge, each log is at most its argument minus 1, and the sum of those is
  `f * (p * b - (1 - p)) ≤ 0`.
  1. hA : 0 < 1 + b * f,  hB : 0 < 1 - f                                             R7, R4
  2. The two log bounds, straight at the wealth factors (no ratio this time):           R11
       g1 : Real.log (1 + b * f) ≤ 1 + b * f - 1
       g2 : Real.log (1 - f) ≤ 1 - f - 1
  3. h0 : growth p b 0 = 0, then rw [h0]:                                           R18, rw
  4. Unfold `growth` and finish with `nlinarith`:                                   R3, R19
       Checkpoint: before the finish the goal is
         `p * Real.log (1 + b * f) + (1 - p) * Real.log (1 - f) ≤ 0`.
       `linarith` fails here, even given `p * g1` and `(1 - p) * g2`: the last step needs the
       product `f * (p * b) ≤ f * (1 - p)`.
-/
-- BEGIN SPEC
theorem no_edge_no_bet (p b : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b)
    (hnoedge : p * b ≤ 1 - p) (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f < 1) :
    growth p b f ≤ growth p b 0 :=
-- END SPEC
  by
    have hA : 0 < 1 + b * f := by positivity
    have hB : 0 < 1 - f := by linarith
    have g1 := Real.log_le_sub_one_of_pos hA
    have g2 := Real.log_le_sub_one_of_pos hB
    have h0 : growth p b 0 = 0 := by simp [growth]
    rw [h0]
    unfold growth
    -- WHY: the bound needs `f * hnoedge`, a product of two hypotheses: `nlinarith`, not `linarith`.
    nlinarith

end M286

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compute the two wealth factors at the Kelly fraction, `1 + b * f*` and `1 - f*`: each is a
    product of `p` or `1 - p` with `1 + b`, up to a factor `1 / b` in the second. Then compare
    `growth p b f` with `growth p b f*` one log at a time. The last two theorems reuse earlier
    work or the same log bound.
H2. kelly_frac_mem: `rw [div_lt_iff₀ hb]` (R1) and `div_pos` (R2), then `unfold kellyFrac`,
    `constructor` and `linarith` twice. kelly_optimal: `obtain ⟨hk0, hk1⟩ := kelly_frac_mem p b
    hp1 hb hedge` (R5); h1, h2 by `unfold kellyFrac; field_simp; ring` (R6); `positivity` (R7);
    `Real.log_le_sub_one_of_pos`, `Real.log_lt_sub_one_of_pos`, `Real.log_div` (R11–R13).
    kelly_growth_pos: `kelly_optimal` at `f = 0` (R17) and `simp [growth]` (R18).
    no_edge_no_bet: R11 at `1 + b * f` and at `1 - f`, then `nlinarith` (R19).
H3. kelly_optimal: `have g2 := Real.log_lt_sub_one_of_pos (div_pos hB hB') hne`,
    `rw [Real.log_div hB.ne' hB'.ne'] at g2` (g1 likewise with `Real.log_le_sub_one_of_pos`), then
    `unfold growth; linarith [mul_le_mul_of_nonneg_left g1 hp0.le, mul_lt_mul_of_pos_left g2 hq]`.
    kelly_growth_pos: `kelly_optimal p b hp0 hp1 hb hedge 0 le_rfl one_pos hk.ne` (R10, R17).
    no_edge_no_bet: `unfold growth; nlinarith` with g1, g2 in the context (R19).
-/
