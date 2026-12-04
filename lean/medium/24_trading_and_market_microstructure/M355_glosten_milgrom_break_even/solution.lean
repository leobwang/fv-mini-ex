/- M355 | Glosten-Milgrom: the competitive ask breaks even | 10-15 min | noncomputable def, real division, field_simp, nlinarith, linear_combination, le_div_iff₀, div_le_iff₀, mul_nonneg, mathlib
GOAL
  An asset is worth `VH` with probability `θ` and `VL` otherwise. The next trader is informed with
  probability `μ` (buys exactly when the value is `VH`) and otherwise buys with probability 1/2.
  `pBuyH`, `pBuyL` are the probabilities that the value is `VH` (resp. `VL`) and the trader buys;
  `ask = E[V | buy]` is their weighted average of `VH, VL`; `EV` is the prior mean. Prove that the
  market maker selling at `ask` breaks even on average, that the uninformed buyers' loss
  `(1 - μ)/2 * (ask - EV)` pays exactly the informed buyers' gain `μ * θ * (VH - ask)`, and that
  `EV ≤ ask ≤ VH`.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M355

/- MODEL: one trade in the Glosten-Milgrom model (the ask side only).
  · Values, probabilities and prices are real numbers (`ℝ`): this is a continuous model, not a tick
    grid. No floats.
  · One period, one unit. The asset's value `V` is `VH` with probability `θ` and `VL` otherwise. A
    trader arrives: with probability `μ` an informed one, who buys exactly when `V = VH`; otherwise an
    uninformed one, who buys with probability 1/2 whatever `V` is.
  · Sign convention: on a buy, the TRADER buys one unit at `ask` and the market maker sells it. The
    market maker's profit on that sale is `ask - V` (cash `+ask`, an asset worth `V` handed over).
    No theorem says it is positive: the first one says its expectation is zero.
  · Probability is frozen as closed forms (no sample space): `pBuyH θ μ = P(V = VH and a buy)
    = θ * (μ + (1 - μ) / 2)` and `pBuyL θ μ = P(V = VL and a buy) = (1 - θ) * ((1 - μ) / 2)`. By
    Bayes' rule `ask = E[V | buy] = (VH * pBuyH + VL * pBuyL) / (pBuyH + pBuyL)`.
  · `EV = θ * VH + (1 - θ) * VL` is the value's prior mean: the mark before any order arrives.
  · 'Competitive' means zero expected profit on a buy: `pBuyH * (ask - VH) + pBuyL * (ask - VL) = 0`.
  · Constraints: `0 < θ < 1`, `0 ≤ μ ≤ 1`, and `VL ≤ VH` where the order of the values matters. Real
    division by `0` is `0` in Lean; the constraints make the buy probability `pBuyH + pBuyL` positive.
-/

-- BEGIN SPEC
/-- Probability that the value is `VH` AND the trader buys: informed traders always buy then,
  uninformed ones half the time. -/
noncomputable def pBuyH (θ μ : ℝ) : ℝ := θ * (μ + (1 - μ) / 2)

/-- Probability that the value is `VL` AND the trader buys: only uninformed traders, half the time. -/
noncomputable def pBuyL (θ μ : ℝ) : ℝ := (1 - θ) * ((1 - μ) / 2)

/-- The competitive ask: the expected value given a buy, `E[V | buy]`. -/
noncomputable def ask (VH VL θ μ : ℝ) : ℝ :=
  (VH * pBuyH θ μ + VL * pBuyL θ μ) / (pBuyH θ μ + pBuyL θ μ)

/-- The prior mean of the value. -/
noncomputable def EV (VH VL θ : ℝ) : ℝ := θ * VH + (1 - θ) * VL
-- END SPEC

/- SKELETON · ask_breaks_even   (replace `sorry` with `by`, then these steps)
  1. The probability of a buy is positive:
       hD : 0 < pBuyH θ μ + pBuyL θ μ                                                   R1 → R3
  2. The first conjunct, as a fact of its own:
       h1 : pBuyH θ μ * (ask VH VL θ μ - VH) + pBuyL θ μ * (ask VH VL θ μ - VL) = 0
     unfold `ask` only (keep `pBuyH`, `pBuyL` folded), clear the denominator:          R1 → R4
     Checkpoint: the goal is then `pBuyH θ μ * (pBuyH θ μ * VH + VL * pBuyL θ μ - VH * (pBuyH θ μ
     + pBuyL θ μ)) + pBuyL θ μ * (…) = (pBuyH θ μ + pBuyL θ μ) * 0`, with no `/` left.
     finish:                                                                            ring
  3. Use `h1` for the first conjunct; the second is left:                               R5
  4. Unfold `pBuyH`, `pBuyL`, `EV` in `h1` and in the goal at once (`ask` stays folded):  R2
     Checkpoint: `h1 : θ * (μ + (1 - μ) / 2) * (ask VH VL θ μ - VH) + (1 - θ) * ((1 - μ) / 2) *
     (ask VH VL θ μ - VL) = 0`, and the goal mentions no `pBuyH`, `pBuyL` or `EV`.
  5. The goal is `h1` rearranged (goal's left minus right = `h1`'s left side):           R6
-/
-- BEGIN SPEC
theorem ask_breaks_even (VH VL θ μ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    pBuyH θ μ * (ask VH VL θ μ - VH) + pBuyL θ μ * (ask VH VL θ μ - VL) = 0 ∧
      (1 - μ) / 2 * (ask VH VL θ μ - EV VH VL θ) = μ * θ * (VH - ask VH VL θ μ) :=
-- END SPEC
  by
    -- WHY: `field_simp` clears `/ (pBuyH θ μ + pBuyL θ μ)` only when it can see that the
    -- denominator is not zero; without `hD` it leaves `(…)⁻¹` terms that `ring` cannot cancel.
    have hD : 0 < pBuyH θ μ + pBuyL θ μ := by
      unfold pBuyH pBuyL
      nlinarith
    have h1 : pBuyH θ μ * (ask VH VL θ μ - VH) + pBuyL θ μ * (ask VH VL θ μ - VL) = 0 := by
      unfold ask
      field_simp
      ring
    refine ⟨h1, ?_⟩
    -- WHY: `unfold … at h1 ⊢` fails because the goal has no `pBuyH`; `simp only` does not mind.
    simp only [pBuyH, pBuyL, EV] at h1 ⊢
    linear_combination h1

/- SKELETON · ask_bounds   (replace `sorry` with `by`, then these steps)
  1. The same `hD : 0 < pBuyH θ μ + pBuyL θ μ` (a `have` belongs to one proof only):   R1 → R3
  2. Split the two inequalities:                                                        constructor
  3. `EV ≤ ask`:
     a. unfold `ask`, multiply the denominator over:                                    R1, R7
     b. unfold `EV`, `pBuyH`, `pBuyL`:                                                  R1
        Checkpoint: the goal is then `(θ * VH + (1 - θ) * VL) * (θ * (μ + (1 - μ) / 2) + (1 - θ) *
        ((1 - μ) / 2)) ≤ VH * (θ * (μ + (1 - μ) / 2)) + VL * ((1 - θ) * ((1 - μ) / 2))`, with no `/`
        by the buy probability left. `nlinarith` alone fails here.
     c. the right side minus the left side is a product of four nonnegative factors:
          key : 0 ≤ θ * (1 - θ) * (μ * (VH - VL))                                       R9, R10, R11
     d. finish:                                                                         R12
  4. `ask ≤ VH`:
     a. unfold `ask`, multiply the denominator over:                                    R1, R8
        Checkpoint: the goal is then `VH * pBuyH θ μ + VL * pBuyL θ μ ≤ VH * (pBuyH θ μ + pBuyL θ μ)`.
     b. hL : 0 ≤ pBuyL θ μ                                                              R1, R13, linarith
     c. key : 0 ≤ pBuyL θ μ * (VH - VL)                                                 R9, R10
     d. finish:                                                                         R12
-/
-- BEGIN SPEC
theorem ask_bounds (VH VL θ μ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hV : VL ≤ VH) :
    EV VH VL θ ≤ ask VH VL θ μ ∧ ask VH VL θ μ ≤ VH :=
-- END SPEC
  by
    have hD : 0 < pBuyH θ μ + pBuyL θ μ := by
      unfold pBuyH pBuyL
      nlinarith
    constructor
    · unfold ask
      rw [le_div_iff₀ hD]
      unfold EV pBuyH pBuyL
      -- WHY: the gap is degree 4 in the atoms; `nlinarith` only multiplies pairs of facts, so
      -- the product is supplied by hand and `linarith` checks the rest.
      have key : 0 ≤ θ * (1 - θ) * (μ * (VH - VL)) :=
        mul_nonneg (mul_nonneg hθ0.le (sub_nonneg.2 hθ1.le)) (mul_nonneg hμ0 (sub_nonneg.2 hV))
      linarith
    · unfold ask
      rw [div_le_iff₀ hD]
      have hL : 0 ≤ pBuyL θ μ := by
        unfold pBuyL
        apply mul_nonneg <;> linarith
      have key : 0 ≤ pBuyL θ μ * (VH - VL) := mul_nonneg hL (sub_nonneg.2 hV)
      linarith

end M355

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every fact about `ask` starts by clearing its denominator, and that needs `pBuyH + pBuyL > 0`
    first: it is `θ * μ + (1 - μ) / 2`, positive because `θ > 0` and `μ ≤ 1` (cases `μ = 1`, `μ < 1`).
    The second conjunct is the first one regrouped by trader type: informed buyers only come when
    `V = VH`, uninformed ones see `V` at its prior mean. For the bounds, `ask - EV` works out to
    `θ * (1 - θ) * μ * (VH - VL) / (pBuyH + pBuyL)` and `VH - ask` to `pBuyL * (VH - VL) / (…)`.
H2. `hD`: `unfold pBuyH pBuyL` then `nlinarith` (R1, R3; `positivity` cannot see `1 - μ ≥ 0`).
    `h1`: `unfold ask`, `field_simp`, `ring` (R1, R4). Second conjunct: `refine ⟨h1, ?_⟩` (R5),
    `simp only [pBuyH, pBuyL, EV] at h1 ⊢` (R2), `linear_combination h1` (R6). Bounds:
    `rw [le_div_iff₀ hD]` / `rw [div_le_iff₀ hD]` (R7, R8), `mul_nonneg`, `sub_nonneg.2`, `.le`
    (R9–R11), `linarith` (R12).
H3. `have key : 0 ≤ θ * (1 - θ) * (μ * (VH - VL)) :=
      mul_nonneg (mul_nonneg hθ0.le (sub_nonneg.2 hθ1.le)) (mul_nonneg hμ0 (sub_nonneg.2 hV))`
    after `unfold ask; rw [le_div_iff₀ hD]; unfold EV pBuyH pBuyL`, then `linarith`.
    For `ask ≤ VH`: `have hL : 0 ≤ pBuyL θ μ := by unfold pBuyL; apply mul_nonneg <;> linarith`,
    `have key := mul_nonneg hL (sub_nonneg.2 hV)`, then `linarith`.
-/
