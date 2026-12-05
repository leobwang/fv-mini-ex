/- H210 | Glosten-Milgrom: the spread widens with informed trading, and prices learn from order flow | 1.5-2 h | noncomputable def, real division, div_eq_div_iff, div_sub_div, div_lt_div_iff₀, StrictMonoOn, nlinarith, field_simp, div_eq_iff, zpow_add₀, List.foldl, induction generalizing, Bayes update, mathlib
GOAL
  The asset's value `V` is `VH` with prior probability `θ` and `VL` otherwise (`VL < VH`). A fraction
  `μ` of traders is informed (buys when `V = VH`, sells when `V = VL`), the rest buy or sell with
  probability 1/2. The quotes are `ask = E[V | buy]`, `bid = E[V | sell]` (Bayes' rule, as in M355),
  `spread = ask - bid`; `EV` is the prior mean of `V`. Prove: (1) `spread = (VH - VL) * (4θ(1 - θ)μ) /
  (1 - μ²(2θ - 1)²)`; (2) `bid ≤ EV ≤ ask` (for `VL ≤ VH`); (3) for `VL < VH` the spread is strictly
  increasing in `μ ∈ [0, 1]` and is `0` exactly when `μ = 0`; (4) after trades `ts` the market maker's
  belief `p = P(V = VH)` has odds `p / (1 - p) = θ / (1 - θ) * ((1 + μ) / (1 - μ)) ^ netFlow ts`
  (`netFlow` = #buys − #sells); (5) `ask` and `bid` are the marks `EV` at the beliefs after a buy, a sell.

GUIDE
  Entries R1–R36: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H210

/- MODEL: the Glosten-Milgrom quote-setting model, both sides, and its learning over many trades.
  · Values, probabilities and prices are real numbers (`ℝ`): a continuous model, not a tick grid.
    No floats. One trade is one unit.
  · The value `V` is `VH` with prior probability `θ` and `VL` otherwise (`0 < θ < 1`), with
    `VL < VH`: (2) assumes `VL ≤ VH` and (3) assumes `VL < VH`; (1), (4), (5) hold for any `VH`, `VL`
    (for `VH = VL` the spread is `0` whatever `μ` is, so (3) would be false). A trader
    arrives: informed with probability `μ` (buys exactly when `V = VH`, sells exactly when
    `V = VL`), uninformed otherwise (buys or sells with probability 1/2, whatever `V` is).
  · Sign convention: a buy (`true`) means the TRADER buys one unit at `ask` and the market maker
    sells it; a sell (`false`) means the trader sells at `bid` and the market maker buys. No theorem
    says anyone makes money: the quotes are the zero-expected-profit ones.
  · Probability is frozen as closed forms, no sample space: `pBuyH θ μ = P(V = VH and a buy)`, and
    likewise `pBuyL`, `pSellH`, `pSellL`. Bayes' rule gives `ask = E[V | buy]`, `bid = E[V | sell]`.
  · The mark before any trade is the prior mean `EV = θ * VH + (1 - θ) * VL`.
  · Learning: the market maker's belief is its probability that `V = VH`. After a buy it moves from
    `θ` to `postBuy μ θ = P(V = VH | buy) = pBuyH θ μ / (pBuyH θ μ + pBuyL θ μ)` (Bayes' rule, with
    the same joint probabilities as the quotes), after a sell to `postSell μ θ`, with the same `μ`
    each time. `belief μ θ ts` folds these updates over the trade list `ts` from its head (the oldest
    trade): time is list position. Any list is allowed (the order flow is adversarial).
  · `netFlow ts : ℤ` is #buys − #sells, by recursion on the list. `odds p = p / (1 - p)`.
  · Prices after trades: the market maker's mark at belief `p` is `EV VH VL p`, and its next quotes
    are `ask VH VL p μ`, `bid VH VL p μ`. (5) says the ask is the mark after one more buy and the bid
    the mark after one more sell; with `θ := belief μ θ₀ ts` it covers the quotes after any history.
  · Real division by `0` is `0` in Lean; the hypotheses (`0 < θ < 1`, `0 ≤ μ ≤ 1`, and `μ < 1` for
    the odds) keep every denominator positive. `μ = 1` (every trader informed) is excluded only in
    (4), where one trade already reveals `V`.
-/

-- BEGIN SPEC
/-- `P(V = VH and a buy)`: informed traders always buy then, uninformed ones half the time. -/
noncomputable def pBuyH (θ μ : ℝ) : ℝ := θ * (μ + (1 - μ) / 2)

/-- `P(V = VL and a buy)`: only uninformed traders, half the time. -/
noncomputable def pBuyL (θ μ : ℝ) : ℝ := (1 - θ) * ((1 - μ) / 2)

/-- `P(V = VH and a sell)`: only uninformed traders, half the time. -/
noncomputable def pSellH (θ μ : ℝ) : ℝ := θ * ((1 - μ) / 2)

/-- `P(V = VL and a sell)`: informed traders always sell then, uninformed ones half the time. -/
noncomputable def pSellL (θ μ : ℝ) : ℝ := (1 - θ) * (μ + (1 - μ) / 2)

/-- The competitive ask, `E[V | buy]`. -/
noncomputable def ask (VH VL θ μ : ℝ) : ℝ :=
  (VH * pBuyH θ μ + VL * pBuyL θ μ) / (pBuyH θ μ + pBuyL θ μ)

/-- The competitive bid, `E[V | sell]`. -/
noncomputable def bid (VH VL θ μ : ℝ) : ℝ :=
  (VH * pSellH θ μ + VL * pSellL θ μ) / (pSellH θ μ + pSellL θ μ)

/-- The prior mean of the value. -/
noncomputable def EV (VH VL θ : ℝ) : ℝ := θ * VH + (1 - θ) * VL

/-- The bid-ask spread. -/
noncomputable def spread (VH VL θ μ : ℝ) : ℝ := ask VH VL θ μ - bid VH VL θ μ

/-- Belief after a buy, by Bayes' rule: `P(V = VH | buy) = P(V = VH and a buy) / P(buy)`, when the
belief before it was `θ`. -/
noncomputable def postBuy (μ θ : ℝ) : ℝ := pBuyH θ μ / (pBuyH θ μ + pBuyL θ μ)

/-- Belief after a sell, by Bayes' rule: `P(V = VH | sell)`, when the belief before it was `θ`. -/
noncomputable def postSell (μ θ : ℝ) : ℝ := pSellH θ μ / (pSellH θ μ + pSellL θ μ)

/-- One Bayes update: `true` is a buy, `false` a sell. -/
noncomputable def update (μ θ : ℝ) (b : Bool) : ℝ := if b then postBuy μ θ else postSell μ θ

/-- The belief after the trades `ts`, oldest first, starting from the prior `θ`. -/
noncomputable def belief (μ θ : ℝ) (ts : List Bool) : ℝ := ts.foldl (update μ) θ

/-- `+1` for a buy, `-1` for a sell. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- Net order flow: the number of buys minus the number of sells. -/
def netFlow : List Bool → ℤ
  | [] => 0
  | b :: bs => sgn b + netFlow bs

/-- The odds of a probability `p`. -/
noncomputable def odds (p : ℝ) : ℝ := p / (1 - p)
-- END SPEC

/- SKELETON · denom_pos   (replace `sorry` with `by`, then these steps)
  (milestone 1; used by every other theorem that divides)
  1. h1 : 0 < θ * (1 + μ) + (1 - θ) * (1 - μ)                                                R1
     h2 : 0 < θ * (1 - μ) + (1 - θ) * (1 + μ)                                                R1
  2. Hand over the first two parts:                                        refine ⟨h1, h2, ?_⟩
  3. The third, `0 < 1 - μ ^ 2 * (2 * θ - 1) ^ 2`, is the product of the first two
     (`ring` checks that); with `h1`, `h2` in the context it closes in one step:                R1
-/
-- MILESTONE (optional: change or delete)
theorem denom_pos (θ μ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    0 < θ * (1 + μ) + (1 - θ) * (1 - μ) ∧ 0 < θ * (1 - μ) + (1 - θ) * (1 + μ) ∧
      0 < 1 - μ ^ 2 * (2 * θ - 1) ^ 2 :=
  by
    have h1 : 0 < θ * (1 + μ) + (1 - θ) * (1 - μ) := by nlinarith
    have h2 : 0 < θ * (1 - μ) + (1 - θ) * (1 + μ) := by nlinarith
    refine ⟨h1, h2, ?_⟩
    -- WHY: `1 - μ ^ 2 * (2 * θ - 1) ^ 2` is the product of the two sums above, so `nlinarith`
    -- succeeds once it may multiply `h1` by `h2`.
    nlinarith

/- SKELETON · ask_eq   (replace `sorry` with `by`, then these steps)
  (milestone 2: the `/ 2` in `pBuyH`, `pBuyL` cancels; used by (1) and (2))
  1. The first denominator from milestone 1, dropping the other two parts:                  R3
       h1 : 0 < θ * (1 + μ) + (1 - θ) * (1 - μ)
  2. hS : 0 < pBuyH θ μ + pBuyL θ μ                                                     R4, R1
  3. Unfold `ask` only, cross-multiply the two fractions:                              R4, R5, R6
     Checkpoint: the goal is then `(VH * pBuyH θ μ + VL * pBuyL θ μ) * (θ * (1 + μ) + (1 - θ) *
     (1 - μ)) = (VH * (θ * (1 + μ)) + VL * ((1 - θ) * (1 - μ))) * (pBuyH θ μ + pBuyL θ μ)`, with
     no `/` outside `pBuyH`, `pBuyL`.
  4. Unfold `pBuyH`, `pBuyL`, then:                                                     R4, ring
-/
-- MILESTONE (optional: change or delete)
theorem ask_eq (VH VL θ μ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ask VH VL θ μ =
      (VH * (θ * (1 + μ)) + VL * ((1 - θ) * (1 - μ))) / (θ * (1 + μ) + (1 - θ) * (1 - μ)) :=
  by
    obtain ⟨h1, -, -⟩ := denom_pos θ μ hθ0 hθ1 hμ0 hμ1
    have hS : 0 < pBuyH θ μ + pBuyL θ μ := by
      unfold pBuyH pBuyL
      nlinarith
    unfold ask
    rw [div_eq_div_iff hS.ne' h1.ne']
    unfold pBuyH pBuyL
    ring

/- SKELETON · bid_eq   (replace `sorry` with `by`, then these steps)
  (milestone 3: the same for the bid; used by (1) and (2))
  1. h2 : 0 < θ * (1 - μ) + (1 - θ) * (1 + μ)   (the second part of milestone 1)           R3
  2. hS : 0 < pSellH θ μ + pSellL θ μ                                                   R4, R1
  3. Unfold `bid` only, cross-multiply:                                                R4, R5, R6
  4. Unfold `pSellH`, `pSellL`, then:                                                   R4, ring
-/
-- MILESTONE (optional: change or delete)
theorem bid_eq (VH VL θ μ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    bid VH VL θ μ =
      (VH * (θ * (1 - μ)) + VL * ((1 - θ) * (1 + μ))) / (θ * (1 - μ) + (1 - θ) * (1 + μ)) :=
  by
    obtain ⟨-, h2, -⟩ := denom_pos θ μ hθ0 hθ1 hμ0 hμ1
    have hS : 0 < pSellH θ μ + pSellL θ μ := by
      unfold pSellH pSellL
      nlinarith
    unfold bid
    rw [div_eq_div_iff hS.ne' h2.ne']
    unfold pSellH pSellL
    ring

/- SKELETON · spread_closed_form   (replace `sorry` with `by`, then these steps)
  Prove milestones 1–3 first.
  1. All three denominators from milestone 1:   h1, h2, h3                                     R3
  2. Unfold `spread`, then rewrite with milestones 2 and 3:                     R4, rw [ask_eq …]
  3. One fraction minus another → one fraction over `h1`'s · `h2`'s denominator:          R7, R6
  4. Cross-multiply with the goal's right side:                                       R5, R2, R6
     Checkpoint: the goal is then a polynomial equation, with no `/` left.
  5. Finish:                                                                               ring
-/
-- BEGIN SPEC
theorem spread_closed_form (VH VL θ μ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) :
    spread VH VL θ μ = (VH - VL) * (4 * θ * (1 - θ) * μ) / (1 - μ ^ 2 * (2 * θ - 1) ^ 2) :=
-- END SPEC
  by
    obtain ⟨h1, h2, h3⟩ := denom_pos θ μ hθ0 hθ1 hμ0 hμ1
    unfold spread
    rw [ask_eq VH VL θ μ hθ0 hθ1 hμ0 hμ1, bid_eq VH VL θ μ hθ0 hθ1 hμ0 hμ1]
    -- WHY: `field_simp` here leaves `⁻¹` terms that `ring` cannot cancel; the two explicit
    -- rewrites, each given its `≠ 0` facts, clear every denominator.
    rw [div_sub_div _ _ h1.ne' h2.ne']
    rw [div_eq_div_iff (mul_pos h1 h2).ne' h3.ne']
    ring

/- SKELETON · bid_le_EV_le_ask   (replace `sorry` with `by`, then these steps)
  Prove milestones 1–3 first.
  1. h1, h2 from milestone 1 (drop the third part):                                          R3
  2. Both gaps are `2 * (that product) / denominator`; build the product:              R9, R10, R11
       key : 0 ≤ (VH - VL) * (θ * ((1 - θ) * μ))
  3. Split the `∧`:                                                                  constructor
  4. `bid ≤ EV`: rewrite with milestone 3, move the denominator over, unfold `EV`:     R8, R4
     Checkpoint: the goal is then `VH * (θ * (1 - μ)) + VL * ((1 - θ) * (1 + μ)) ≤ (θ * VH + (1 -
     θ) * VL) * (θ * (1 - μ) + (1 - θ) * (1 + μ))`.
     finish:                                                                                R12
  5. `EV ≤ ask`: the same with milestone 2 and the other lemma:                       R13, R4, R12
-/
-- BEGIN SPEC
theorem bid_le_EV_le_ask (VH VL θ μ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hV : VL ≤ VH) :
    bid VH VL θ μ ≤ EV VH VL θ ∧ EV VH VL θ ≤ ask VH VL θ μ :=
-- END SPEC
  by
    obtain ⟨h1, h2, -⟩ := denom_pos θ μ hθ0 hθ1 hμ0 hμ1
    -- WHY: both gaps are `2 * key / denominator`, a product of four factors: `nlinarith` only
    -- multiplies pairs of hypotheses, so the product is built by hand.
    have key : 0 ≤ (VH - VL) * (θ * ((1 - θ) * μ)) :=
      mul_nonneg (sub_nonneg.2 hV) (mul_nonneg hθ0.le (mul_nonneg (sub_nonneg.2 hθ1.le) hμ0))
    constructor
    · rw [bid_eq VH VL θ μ hθ0 hθ1 hμ0 hμ1, div_le_iff₀ h2]
      unfold EV
      linarith
    · rw [ask_eq VH VL θ μ hθ0 hθ1 hμ0 hμ1, le_div_iff₀ h1]
      unfold EV
      linarith

/- SKELETON · cross_mono   (replace `sorry` with `by`, then these steps)
  (milestone 4: the cross-multiplied monotonicity step, `c` plays `2 * θ - 1`)
  1. The product that makes the gap nonnegative:                                  R9, R14, R15
       h : 0 ≤ c ^ 2 * μ * μ'
  2. Finish (`μ' * (1 - c²μ²) - μ * (1 - c²μ'²) = (μ' - μ) * (1 + c²μμ')`):                  R1
-/
-- MILESTONE (optional: change or delete)
theorem cross_mono (c μ μ' : ℝ) (hμ0 : 0 ≤ μ) (hlt : μ < μ') :
    μ * (1 - c ^ 2 * μ' ^ 2) < μ' * (1 - c ^ 2 * μ ^ 2) :=
  by
    have h : 0 ≤ c ^ 2 * μ * μ' := mul_nonneg (mul_nonneg (sq_nonneg c) hμ0) (hμ0.trans hlt.le)
    nlinarith

/- SKELETON · spread_strictMonoOn   (replace `sorry` with `by`, then these steps)
  Prove (1) and milestone 4 first.
  1. Introduce the two points, their memberships and `μ < μ'`:                               R16
  2. Take both memberships apart:   hμ0 hμ1, hμ0' hμ1'                                       R17
  3. The third denominator of milestone 1 at `μ` and at `μ'`:   h3, h3'                     R3
  4. hK : 0 < (VH - VL) * (4 * θ * (1 - θ))                                                  R18
  5. Milestone 4 at `c := 2 * θ - 1`, times `hK`:                                            R19
       hc : (VH - VL) * (4 * θ * (1 - θ)) * (μ * (1 - (2 * θ - 1) ^ 2 * μ' ^ 2)) <
            (VH - VL) * (4 * θ * (1 - θ)) * (μ' * (1 - (2 * θ - 1) ^ 2 * μ ^ 2))
  6. Apply the two `fun`s to their arguments:                                                R20
  7. Rewrite with (1) twice, then cross-multiply:                rw [spread_closed_form …], R21
     Checkpoint: the goal is then `(VH - VL) * (4 * θ * (1 - θ) * μ) * (1 - μ' ^ 2 * (2 * θ - 1) ^ 2) <
     (VH - VL) * (4 * θ * (1 - θ) * μ') * (1 - μ ^ 2 * (2 * θ - 1) ^ 2)`.
  8. That is `hc` regrouped:                                                                 R12
-/
-- BEGIN SPEC
theorem spread_strictMonoOn (VH VL θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hV : VL < VH) :
    StrictMonoOn (fun μ => spread VH VL θ μ) (Set.Icc 0 1) :=
-- END SPEC
  by
    intro μ hμ μ' hμ' hlt
    obtain ⟨hμ0, hμ1⟩ := hμ
    obtain ⟨hμ0', hμ1'⟩ := hμ'
    obtain ⟨-, -, h3⟩ := denom_pos θ μ hθ0 hθ1 hμ0 hμ1
    obtain ⟨-, -, h3'⟩ := denom_pos θ μ' hθ0 hθ1 hμ0' hμ1'
    -- WHY: `positivity` reads `hV : VL < VH` and `hθ1 : θ < 1` for the factors `VH - VL`, `1 - θ`.
    have hK : 0 < (VH - VL) * (4 * θ * (1 - θ)) := by positivity
    have hc := mul_lt_mul_of_pos_left (cross_mono (2 * θ - 1) μ μ' hμ0 hlt) hK
    -- WHY: the goal is `(fun μ => spread VH VL θ μ) μ < …`; `rw` cannot see `spread VH VL θ μ`
    -- inside an unapplied `fun`, so beta-reduce first.
    simp only
    rw [spread_closed_form VH VL θ μ hθ0 hθ1 hμ0 hμ1,
      spread_closed_form VH VL θ μ' hθ0 hθ1 hμ0' hμ1', div_lt_div_iff₀ h3 h3']
    linarith

/- SKELETON · spread_eq_zero_iff   (replace `sorry` with `by`, then these steps)
  Prove (1) and (3a) first.
  1. h0 : spread VH VL θ 0 = 0: rewrite with (1) at `μ := 0`, then `simp`                  R22
  2. Split the `↔`:                                                                  constructor
  3. `→`: intro h; argue by contradiction:                                                    R23
       hpos : 0 < μ                                                                           R24
       hlt := (3a) applied to `0 < μ`:  `0` and `μ` are both in `[0, 1]`                R25, R22
     `hlt`, `h` and `h0` contradict each other (`linarith` reads through the `fun`s):        R12
  4. `←`: intro h; rw [h], then `h0`.
-/
-- BEGIN SPEC
theorem spread_eq_zero_iff (VH VL θ μ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) (hV : VL < VH) :
    spread VH VL θ μ = 0 ↔ μ = 0 :=
-- END SPEC
  by
    have h0 : spread VH VL θ 0 = 0 := by
      rw [spread_closed_form VH VL θ 0 hθ0 hθ1 le_rfl zero_le_one]
      simp
    constructor
    · intro h
      by_contra hne
      have hpos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hne)
      -- WHY: a positive `μ` sits strictly above `0` in `[0, 1]`, so (3a) makes its spread positive.
      have hlt := spread_strictMonoOn VH VL θ hθ0 hθ1 hV ⟨le_rfl, zero_le_one⟩ ⟨hμ0, hμ1⟩ hpos
      linarith
    · intro h
      rw [h]
      exact h0

/- SKELETON · odds_step   (replace `sorry` with `by`, then these steps)
  (milestone 5: one trade keeps the belief in (0, 1) and multiplies its odds; used by (4))
  1. Facts for `field_simp` and the bounds (μ < 1 here, so all four joint probabilities are > 0):
       hθ' : 1 - θ ≠ 0,  hμ' : 1 - μ ≠ 0                                                linarith
       hBH : 0 < pBuyH θ μ,  hBL : 0 < pBuyL θ μ,  hSH : 0 < pSellH θ μ,  hSL : 0 < pSellL θ μ  R2
  2. One goal per trade direction:                                                             R26
  3. In each case: evaluate `update` and `sgn`, then the power `^ 1` / `^ (-1)`:            R27, R28
     Checkpoint (case `false`): the goal is then `(0 < postSell μ θ ∧ postSell μ θ < 1) ∧
     odds (postSell μ θ) = odds θ * ((1 + μ) / (1 - μ))⁻¹`.
     unfold `odds` and the posterior (not `pSellH`, `pSellL`), split into three goals:
                                                                   R4, refine ⟨⟨?_, ?_⟩, ?_⟩
     a. `0 < …`:                                                                         R29
     b. `… < 1`:                                                                    R30, R12
     c. the odds: clear the fractions, then cancel the `pSellH θ μ + pSellL θ μ - pSellH θ μ`
        left in the denominator and move it across:                                R31, R35, R36
        Checkpoint (case `false`): the goal is then
        `pSellH θ μ * (1 - θ) * (1 + μ) = θ * (1 - μ) * pSellL θ μ`, with no `/` left.
        finish: unfold `pSellH`, `pSellL`, then                                       R4, ring
-/
-- MILESTONE (optional: change or delete)
theorem odds_step (μ θ : ℝ) (b : Bool) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    (0 < update μ θ b ∧ update μ θ b < 1) ∧
      odds (update μ θ b) = odds θ * ((1 + μ) / (1 - μ)) ^ sgn b :=
  by
    -- WHY: `field_simp` needs every factor it cancels to be known nonzero, in this literal form.
    have hθ' : 1 - θ ≠ 0 := by linarith
    have hμ' : 1 - μ ≠ 0 := by linarith
    -- WHY: `mul_pos` sees through the names: `pBuyH θ μ` unfolds to `θ * (μ + (1 - μ) / 2)`.
    have hBH : 0 < pBuyH θ μ := mul_pos hθ0 (by linarith)
    have hBL : 0 < pBuyL θ μ := mul_pos (by linarith) (by linarith)
    have hSH : 0 < pSellH θ μ := mul_pos hθ0 (by linarith)
    have hSL : 0 < pSellL θ μ := mul_pos (by linarith) (by linarith)
    cases b
    · simp only [update, sgn, Bool.false_eq_true, ↓reduceIte]
      rw [zpow_neg_one]
      unfold odds postSell
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact div_pos hSH (by linarith)
      · rw [div_lt_one (by linarith)]
        linarith
      · -- WHY: with `pSellH`, `pSellL` still folded, `field_simp` writes `1 - a / (a + b)` as
        -- `(a + b - a) / (a + b)` and does not simplify `a + b - a`; R35 does, then R36 clears it.
        field_simp
        rw [add_sub_cancel_left, div_eq_iff hSL.ne']
        unfold pSellH pSellL
        ring
    · simp only [update, sgn, ↓reduceIte]
      rw [zpow_one]
      unfold odds postBuy
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact div_pos hBH (by linarith)
      · rw [div_lt_one (by linarith)]
        linarith
      · field_simp
        rw [add_sub_cancel_left, div_eq_iff hBL.ne']
        unfold pBuyH pBuyL
        ring

/- SKELETON · odds_belief   (replace `sorry` with `by`, then these steps)
  Prove milestone 5 first.
  1. hr : (1 + μ) / (1 - μ) ≠ 0                                                         R29, R6
  2. Induction on `ts`, letting the prior `θ` vary (`belief` continues from `update μ θ b`):  R32
  3. nil: `simp` with `belief` and `netFlow`.
  4. cons b bs: milestone 5 at `θ` and `b`:                                                  R3
       h0 : 0 < update μ θ b,  h1 : update μ θ b < 1,
       hodds : odds (update μ θ b) = odds θ * ((1 + μ) / (1 - μ)) ^ sgn b
     h2 := ih (update μ θ b) h0 h1
     unfold `belief`, `List.foldl` and `netFlow` in `h2` and the goal at once:               R33
     Checkpoint: the goal is then `odds (List.foldl (update μ) (update μ θ b) bs) = odds θ * ((1 +
     μ) / (1 - μ)) ^ (sgn b + netFlow bs)`.
     rewrite with `h2`, `hodds`, then split the power:                         rw [h2, hodds], R34
     finish:                                                                               ring
-/
-- BEGIN SPEC
theorem odds_belief (μ θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (ts : List Bool) :
    odds (belief μ θ ts) = odds θ * ((1 + μ) / (1 - μ)) ^ netFlow ts :=
-- END SPEC
  by
    have hr : (1 + μ) / (1 - μ) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    -- WHY: `belief μ θ (b :: bs)` continues from the NEW prior `update μ θ b`, so the induction
    -- hypothesis must hold for every prior (and its hypotheses `0 < θ < 1` come along).
    induction ts generalizing θ with
    | nil => simp [belief, netFlow]
    | cons b bs ih =>
      obtain ⟨⟨h0, h1⟩, hodds⟩ := odds_step μ θ b hθ0 hθ1 hμ0 hμ1
      have h2 := ih (update μ θ b) h0 h1
      simp only [belief, List.foldl_cons, netFlow] at h2 ⊢
      rw [h2, hodds, zpow_add₀ hr]
      ring

/- SKELETON · quotes_are_posterior_marks   (replace `sorry` with `by`, then these steps)
  1. Both denominators positive (`μ = 1` is allowed here, so prove the sums, not the parts):
       hB : 0 < pBuyH θ μ + pBuyL θ μ,  hS : 0 < pSellH θ μ + pSellL θ μ                R4, R1
  2. Split the `∧`:                                                                  constructor
  3. Ask half: unfold `ask`, `EV`, `postBuy` (leave `pBuyH`, `pBuyL` folded), clear fractions:
                                                                                        R4, R31
     Checkpoint: the goal is then `VH * pBuyH θ μ + VL * pBuyL θ μ = VH * pBuyH θ μ + VL *
     (pBuyH θ μ + pBuyL θ μ - pBuyH θ μ)`, with no `/` left.
     finish:                                                                               ring
  4. Bid half: the same with `bid`, `postSell`:                                    R4, R31, ring
-/
-- BEGIN SPEC
theorem quotes_are_posterior_marks (VH VL θ μ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) :
    ask VH VL θ μ = EV VH VL (postBuy μ θ) ∧ bid VH VL θ μ = EV VH VL (postSell μ θ) :=
-- END SPEC
  by
    -- WHY: `μ = 1` is allowed, so `pBuyL θ 1 = 0`: only the sums are positive, not every part.
    have hB : 0 < pBuyH θ μ + pBuyL θ μ := by
      unfold pBuyH pBuyL
      nlinarith
    have hS : 0 < pSellH θ μ + pSellL θ μ := by
      unfold pSellH pSellL
      nlinarith
    constructor
    · -- WHY: unfolding `pBuyH`, `pBuyL` as well would bring back the `/ 2`, which `field_simp`
      -- then cannot clear; folded, they are atoms and `hB` is exactly the fact it needs.
      unfold ask EV postBuy
      field_simp
      ring
    · unfold bid EV postSell
      field_simp
      ring

end H210

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every denominator is positive once `0 < θ < 1` and `0 ≤ μ ≤ 1`, and `1 - μ²(2θ - 1)²` is the
    product of the ask's and the bid's: prove that once (milestone 1). Then clear the `/ 2` of
    `pBuyH` etc. (milestones 2, 3); after that every part is one cross-multiplication followed by
    `ring` or `linarith`. (3) is (1) plus milestone 4 multiplied by the positive constant
    `(VH - VL) * 4θ(1 - θ)`; `spread = 0 → μ = 0` follows from (3a): `μ > 0` would give
    `spread 0 < spread μ`. For (4), one buy multiplies the odds by `(1 + μ)/(1 - μ)`, one sell
    divides them by it; fold that over the list. (5) is the same fraction written two ways: keep
    `pBuyH`, `pBuyL` folded and the `/ 2` never appears.
H2. Denominators: `nlinarith` (R1). Milestones 2, 3: `div_eq_div_iff` (R5) with `.ne'` (R6).
    (1): `div_sub_div` (R7), then `div_eq_div_iff` with `mul_pos` (R2). (2): `div_le_iff₀` /
    `le_div_iff₀` (R8, R13) and a `key` product (R9–R11) for `linarith` (R12). (3a): `intro`
    (R16), `positivity` (R18), `mul_lt_mul_of_pos_left` (R19), `div_lt_div_iff₀` (R21).
    (3b): `by_contra` (R23), `lt_of_le_of_ne` (R24), apply (3a) (R25). (4): `cases b` (R26),
    `field_simp` with `≠ 0` facts (R31), `add_sub_cancel_left` (R35), `div_eq_iff` (R36),
    `induction ts generalizing θ` (R32), `zpow_add₀` (R34). (5): `unfold`, `field_simp`, `ring`.
H3. (1): `unfold spread; rw [ask_eq …, bid_eq …, div_sub_div _ _ h1.ne' h2.ne',
    div_eq_div_iff (mul_pos h1 h2).ne' h3.ne']; ring`.
    (3a): `have hc := mul_lt_mul_of_pos_left (cross_mono (2 * θ - 1) μ μ' hμ0 hlt) hK`, then
    `simp only; rw [spread_closed_form …, spread_closed_form …, div_lt_div_iff₀ h3 h3']; linarith`.
    Milestone 5, odds in case `false`: `field_simp; rw [add_sub_cancel_left, div_eq_iff hSL.ne'];
    unfold pSellH pSellL; ring`.
    (4), cons case: `obtain ⟨⟨h0, h1⟩, hodds⟩ := odds_step μ θ b hθ0 hθ1 hμ0 hμ1`,
    `have h2 := ih (update μ θ b) h0 h1`, `simp only [belief, List.foldl_cons, netFlow] at h2 ⊢`,
    `rw [h2, hodds, zpow_add₀ hr]; ring`.
    (5), ask half: `unfold ask EV postBuy; field_simp; ring`, with `hB` in the context.
-/
