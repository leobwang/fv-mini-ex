/- H211 | Kyle's one-period linear equilibrium | 1-1.5 h | Kyle model, linear equilibrium, instantiating a ∀ hypothesis, field_simp at, linear_combination, le_antisymm, pow_eq_zero_iff, uniqueness of the maximiser, Real.sqrt_eq_iff_mul_self_eq, Real.sq_sqrt, rintro rfl, obtain from an iff, comparative statics, Real.sqrt_lt_sqrt, div_lt_div_of_pos_left, milestones, mathlib
GOAL
  Kyle's model (symbols in MODEL below): prove (1) `IsEq ↔ β = σu / √S0 ∧ lam = √S0 / (2 * σu)`;
  at equilibrium (2) the insider's ex-ante profit is `σu * √S0 / 2` and (3) the posterior variance
  is `S0 / 2`; (4) the equilibrium `lam` rises strictly with `S0` and falls strictly with `σu`.

GUIDE
  Entries R1–R22: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H211

/- MODEL: one batch auction with an informed trader (Kyle 1985, one period, linear strategies).
  · Symbols: the asset's value `v` has prior mean `p0` and prior variance `S0 > 0`; `a = v - p0` is
    the insider's private surprise. Noise traders send `u` (mean `0`, standard deviation `σu > 0`).
    The insider sends the linear order `x = β * a`; the market maker sees only `x + u` and fills it
    at `p0 + lam * (x + u)` (`lam` is the price impact). `IsEq` (below) is a linear equilibrium:
    `0 < lam`, the order `β * a` is optimal for every `a`, and the market maker is efficient.
  · Everything is a real number (`ℝ`): a continuous model, not a tick-level book. No floats.
  · Sign convention: `x > 0` means the insider BUYS `x` units at the clearing price (cash `-x * price`,
    position `+x`); `x < 0` is a sale. The noise order `u` follows the same convention.
  · The mark is the true value `v`: the insider's profit is `x * (v - price)`.
  · One period, no time index: both orders arrive together and fill at one price.
  · There is no probability space in this file: facts from distribution theory are FROZEN as
    named definitions, not proved:
      - `E[u] = 0` is folded into `profit`: averaging `x * (v - p0 - lam * (x + u))` over `u` gives
        `x * (a - lam * x)`;
      - `mmEff`: the price is `E[v | x + u]`, which for jointly Gaussian `v, u` is linear with slope
        `Cov(v, x + u) / Var(x + u) = β * S0 / (β ^ 2 * S0 + σu ^ 2)` (the Gaussian projection);
      - `exAnteProfit S0 β lam = β * S0 - lam * β ^ 2 * S0` is the average over `a` of
        `profit lam a (β * a) = (β - lam * β ^ 2) * a ^ 2`, using `E[a ^ 2] = S0`;
      - `postVar S0 β lam = S0 - lam * β * S0` is `Var(v | x + u) = S0 - Cov ^ 2 / Var`, written
        with the slope `lam` of `mmEff`.
  · Optimality is explicit: `β` is a best response to `lam` when `∀ a x, profit lam a x ≤
    profit lam a (β * a)`. No existence or uniqueness theorem is assumed; (1) proves both.
  · (2) is an identity at equilibrium, not a claim that trading is profitable in general.
  · (4) compares two markets, each in equilibrium: the primed one has a larger `S0'` (first half)
    or a larger `σu'` (second half), and its equilibrium is `β', lam'`.
-/

-- BEGIN SPEC
/-- The insider's expected profit from the order `x` when the surprise is `a = v - p0`. -/
def profit (lam a x : ℝ) : ℝ := x * (a - lam * x)

/-- Market-maker efficiency (frozen Gaussian projection): the slope is `Cov / Var`. -/
noncomputable def mmEff (S0 σu β lam : ℝ) : Prop := lam = β * S0 / (β ^ 2 * S0 + σu ^ 2)

/-- Linear equilibrium: positive impact, insider optimality for every surprise, efficiency. -/
def IsEq (S0 σu β lam : ℝ) : Prop :=
  0 < lam ∧ (∀ a x, profit lam a x ≤ profit lam a (β * a)) ∧ mmEff S0 σu β lam

/-- The insider's ex-ante expected profit `E[(β - lam * β ^ 2) * a ^ 2]` with `E[a ^ 2] = S0`. -/
def exAnteProfit (S0 β lam : ℝ) : ℝ := β * S0 - lam * β ^ 2 * S0

/-- The posterior variance of `v` after the market maker sees the order flow. -/
def postVar (S0 β lam : ℝ) : ℝ := S0 - lam * β * S0
-- END SPEC

-- MILESTONE (optional: change or delete)
/- SKELETON · best_response_slope   (milestone 1: prove it first; used in (1) and (3))
  (replace `sorry` with `by`, then these steps)
  1. Use the optimality at the surprise `a = 1` and the order `x = 1 / (2 * lam)` (the best
     order for `a = 1`):                                                                    R1
       h1 : profit lam 1 (1 / (2 * lam)) ≤ profit lam 1 (β * 1)
  2. Unfold `profit` in `h1`, then clear its divisions (`hlam` must be in the context):    R2, R3
     Checkpoint: `h1 : 2 - 1 ≤ 2 ^ 2 * lam * β * (1 - lam * β)`, with no `/` left.
  3. That is a square bounded by zero; rearranged:                                          R4
       hsq : (2 * lam * β - 1) ^ 2 ≤ 0
  4. A square is also `≥ 0`, so it is `0`, and then so is its base:                     R5, R6
       h0 : (2 * lam * β - 1) ^ 2 = 0
       hl : 2 * lam * β - 1 = 0
  5. linarith
-/
theorem best_response_slope (lam β : ℝ) (hlam : 0 < lam)
    (h : ∀ a x, profit lam a x ≤ profit lam a (β * a)) : 2 * lam * β = 1 :=
  by
    have h1 := h 1 (1 / (2 * lam))
    simp only [profit] at h1
    -- WHY: `field_simp` may multiply an inequality through by `2 * lam` only because it can
    -- see `hlam : 0 < lam`; with `lam ≠ 0` alone it leaves `(2 - 1) / lam ≤ …`.
    field_simp at h1
    have hsq : (2 * lam * β - 1) ^ 2 ≤ 0 := by linear_combination h1
    have h0 : (2 * lam * β - 1) ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    have hl : 2 * lam * β - 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp h0
    linarith

-- MILESTONE (optional: change or delete)
/- SKELETON · fixed_point   (milestone 2: used in (1))
  (replace `sorry` with `by`, then these steps)
  1. Solve `hb` for `β`:                                                                R7, linarith
       hβ : β = 1 / (2 * lam)
  2. Unfold `mmEff` in `hm` and substitute `hβ` there:                                       R8
     Checkpoint: `hm : lam = 1 / (2 * lam) * S0 / ((1 / (2 * lam)) ^ 2 * S0 + σu ^ 2)`.
  3. Clear the divisions in the fixed-point equation (`hS`, `hlam` in the context):           R3
     Checkpoint: `hm : S0 + lam ^ 2 * 2 ^ 2 * σu ^ 2 = 2 * S0`, with no `/` left.
  4. linarith
-/
theorem fixed_point (S0 σu β lam : ℝ) (hS : 0 < S0) (hlam : 0 < lam)
    (hb : 2 * lam * β = 1) (hm : mmEff S0 σu β lam) : 4 * lam ^ 2 * σu ^ 2 = S0 :=
  by
    have hβ : β = 1 / (2 * lam) := by
      field_simp
      linarith
    rw [mmEff, hβ] at hm
    -- WHY: the denominator `S0 + 4 * lam ^ 2 * σu ^ 2` is nonzero only because `hS : 0 < S0`
    -- is in the context; without it `field_simp` stops at `1 = 2 * S0 / (…)`.
    field_simp at hm
    linarith

-- MILESTONE (optional: change or delete)
/- SKELETON · sqrt_identify   (milestone 3: used in (1))
  (replace `sorry` with `by`, then these steps)
  1. `√S0 = y` ↔ `S0 = y * y` for `y = 2 * lam * σu ≥ 0`:                            R9, R10, R11
     Checkpoint: the goal is then `S0 = 2 * lam * σu * (2 * lam * σu)`, with no `√` left.
  2. That is `h4` rearranged:                                                               R4
-/
theorem sqrt_identify (S0 σu lam : ℝ) (hS : 0 < S0) (hσ : 0 < σu) (hlam : 0 < lam)
    (h4 : 4 * lam ^ 2 * σu ^ 2 = S0) : Real.sqrt S0 = 2 * lam * σu :=
  by
    rw [Real.sqrt_eq_iff_mul_self_eq hS.le (by positivity)]
    linear_combination -h4

-- MILESTONE (optional: change or delete)
/- SKELETON · optimal_of_slope   (milestone 4: the converse of milestone 1; used in (1))
  (replace `sorry` with `by`, then these steps)
  1. intro a x; solve `hb` for `β` as in milestone 2:                                   R7, linarith
       hβ : β = 1 / (2 * lam)
  2. The best profit in closed form:
       e : profit lam a (β * a) = a ^ 2 / (4 * lam)
     proof: rw [hβ], unfold `profit`, clear the divisions, then ring                   R2, R7
  3. Both sides in closed form, then the division out of the way:               R12 (R11)
       rw [e, profit, …]
     Checkpoint: the goal is then `x * (a - lam * x) * (4 * lam) ≤ a ^ 2`, with no `/` left.
  4. Complete the square: the gap is `(2 * lam * x - a) ^ 2`:                               R13
-/
theorem optimal_of_slope (lam β : ℝ) (hlam : 0 < lam) (hb : 2 * lam * β = 1) :
    ∀ a x, profit lam a x ≤ profit lam a (β * a) :=
  by
    intro a x
    have hβ : β = 1 / (2 * lam) := by
      field_simp
      linarith
    have e : profit lam a (β * a) = a ^ 2 / (4 * lam) := by
      rw [hβ]
      simp only [profit]
      field_simp
      ring
    rw [e, profit, le_div_iff₀ (by positivity)]
    -- WHY: `4 * lam * (a ^ 2 / (4 * lam) - x * (a - lam * x)) = (2 * lam * x - a) ^ 2`; bare
    -- `nlinarith` does not find this square, and with `β` still in the goal it fails even with it.
    nlinarith [sq_nonneg (2 * lam * x - a)]

/- SKELETON · kyle_eq_iff   (replace `sorry` with `by`, then these steps)
  1. Split the `↔`:                                                                         R14
  2. mp: `IsEq` is a three-way `∧`; take it apart into `hlam hopt hm`:                       R15
     a. milestones 1, 2, 3 in turn, each applied to the facts so far:                        R1
          hb : 2 * lam * β = 1
          h4 : 4 * lam ^ 2 * σu ^ 2 = S0
          hs : √S0 = 2 * lam * σu
     b. rw [hs]
        Checkpoint: the goal is then
          `β = σu / (2 * lam * σu) ∧ lam = 2 * lam * σu / (2 * σu)`, with no `√` left.
     c. split the `∧`; in each half clear the divisions; the first then needs `hb`:  R7, linarith
  3. mpr: substitute both equations:                                                         R16
     Checkpoint: the goal is then `IsEq S0 σu (σu / √S0) (√S0 / (2 * σu))`.
     a. the slope fact for milestone 4 (its divisions clear at once):                         R7
          hb : 2 * (√S0 / (2 * σu)) * (σu / √S0) = 1
     b. build the three parts: `refine ⟨by positivity, milestone 4 …, ?_⟩`:            R11, R1
     c. what is left is `mmEff`; unfold it and clear the divisions:                      R17, R7
        Checkpoint: the goal is then `S0 + √S0 ^ 2 = 2 * S0`.
     d. rw with the square of the square root, then ring:                               R18, R10
-/
-- BEGIN SPEC
theorem kyle_eq_iff (S0 σu β lam : ℝ) (hS : 0 < S0) (hσ : 0 < σu) :
    IsEq S0 σu β lam ↔ β = σu / Real.sqrt S0 ∧ lam = Real.sqrt S0 / (2 * σu) :=
-- END SPEC
  by
    constructor
    · rintro ⟨hlam, hopt, hm⟩
      have hb := best_response_slope lam β hlam hopt
      have h4 := fixed_point S0 σu β lam hS hlam hb hm
      have hs := sqrt_identify S0 σu lam hS hσ hlam h4
      rw [hs]
      constructor
      · field_simp
        linarith
      · field_simp
    · rintro ⟨rfl, rfl⟩
      have hb : 2 * (Real.sqrt S0 / (2 * σu)) * (σu / Real.sqrt S0) = 1 := by
        field_simp
      refine ⟨by positivity, optimal_of_slope _ _ (by positivity) hb, ?_⟩
      unfold mmEff
      -- WHY: `field_simp` knows `√S0 ≠ 0` from `hS : 0 < S0`, but it does not simplify
      -- `√S0 ^ 2` to `S0`; that is `Real.sq_sqrt`, which needs `0 ≤ S0`.
      field_simp
      rw [Real.sq_sqrt hS.le]
      ring

/- SKELETON · insider_profit_eq   (replace `sorry` with `by`, then these steps)
  1. (1) forward on `h`, substituting both equations at once:                                R19
     Checkpoint: the goal is then
       `exAnteProfit S0 (σu / √S0) (√S0 / (2 * σu)) = σu * √S0 / 2`.
  2. unfold `exAnteProfit` and clear the divisions:                                     R17, R7
     Checkpoint: the goal is then `S0 * (2 - 1) = √S0 ^ 2`.
  3. rw with the square of the square root, then ring:                                  R18, R10
-/
-- BEGIN SPEC
theorem insider_profit_eq (S0 σu β lam : ℝ) (hS : 0 < S0) (hσ : 0 < σu)
    (h : IsEq S0 σu β lam) : exAnteProfit S0 β lam = σu * Real.sqrt S0 / 2 :=
-- END SPEC
  by
    obtain ⟨rfl, rfl⟩ := (kyle_eq_iff S0 σu β lam hS hσ).mp h
    unfold exAnteProfit
    field_simp
    rw [Real.sq_sqrt hS.le]
    ring

/- SKELETON · posterior_variance_eq   (replace `sorry` with `by`, then these steps)
  The closed forms are not needed: optimality alone fixes `lam * β = 1 / 2`.
  1. Take `h` apart, keeping `hlam` and `hopt` (drop `mmEff`):                               R19
  2. Milestone 1:                                                                            R1
       hb : 2 * lam * β = 1
  3. unfold `postVar`:                                                                       R17
     Checkpoint: the goal is then `S0 - lam * β * S0 = S0 / 2`.
  4. The goal is `hb` times a constant, rearranged:                                          R4
-/
-- BEGIN SPEC
theorem posterior_variance_eq (S0 σu β lam : ℝ) (h : IsEq S0 σu β lam) :
    postVar S0 β lam = S0 / 2 :=
-- END SPEC
  by
    obtain ⟨hlam, hopt, -⟩ := h
    have hb := best_response_slope lam β hlam hopt
    unfold postVar
    -- WHY: `S0 - lam * β * S0 - S0 / 2 = (-S0 / 2) * (2 * lam * β - 1)`: the goal is `hb` scaled.
    linear_combination (-S0 / 2) * hb

/- SKELETON · eq_lam_monotone   (replace `sorry` with `by`, then these steps)
  1. Split the `∧`:                                                                   constructor
  2. In each half: intro hlt h h'; then the positivity fact (1) needs for the primed market,
     by `linarith` from `hlt`:
       hS' : 0 < S0'          (second half: hσ' : 0 < σu')
  3. (1) forward on `h`, then on `h'`, keeping only the `lam` equation and substituting it:    R19
     Checkpoint (first half): the goal is then `√S0 / (2 * σu) < √S0' / (2 * σu)`.
     Checkpoint (second half): the goal is then `√S0 / (2 * σu') < √S0 / (2 * σu)`.
  4. First half: a larger number has a larger root, divided by the same positive
     number:                                                                  R20, R10, R21, R11
  5. Second half: the same positive number over a larger denominator:             R22, R11, linarith
-/
-- BEGIN SPEC
theorem eq_lam_monotone (S0 S0' σu σu' β β' lam lam' : ℝ) (hS : 0 < S0) (hσ : 0 < σu) :
    (S0 < S0' → IsEq S0 σu β lam → IsEq S0' σu β' lam' → lam < lam') ∧
    (σu < σu' → IsEq S0 σu β lam → IsEq S0 σu' β' lam' → lam' < lam) :=
-- END SPEC
  by
    constructor
    · intro hlt h h'
      -- WHY: (1) needs `0 < S0'` for the primed market; it follows from `hS` and `hlt`.
      have hS' : 0 < S0' := by linarith
      obtain ⟨-, rfl⟩ := (kyle_eq_iff S0 σu β lam hS hσ).mp h
      obtain ⟨-, rfl⟩ := (kyle_eq_iff S0' σu β' lam' hS' hσ).mp h'
      exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt hS.le hlt) (by positivity)
    · intro hlt h h'
      have hσ' : 0 < σu' := by linarith
      obtain ⟨-, rfl⟩ := (kyle_eq_iff S0 σu β lam hS hσ).mp h
      obtain ⟨-, rfl⟩ := (kyle_eq_iff S0 σu' β' lam' hS hσ').mp h'
      -- WHY: `div_lt_div_of_pos_left` wants the SMALLER denominator `2 * σu` as its `c`.
      exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)

end H211

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The heart is the → direction of (1), in three steps. Optimality at one surprise already pins
    the slope: at `a = 1` the best order is `1 / (2 * lam)`, and `β * 1` doing at least as well
    forces `(2 * lam * β - 1) ^ 2 ≤ 0`, so `β = 1 / (2 * lam)` (milestone 1). Putting that into
    `mmEff` gives the fixed point `4 * lam ^ 2 * σu ^ 2 = S0` (milestone 2), and a positive `lam`
    with that square is `√S0 / (2 * σu)` (milestone 3). The ← direction is completing the square
    (milestone 4) plus `(√S0) ^ 2 = S0`. (2) and (4) follow from (1); (3) needs only milestone 1.
    In (4), use (1) on both markets to replace `lam` and `lam'` by their formulas.
H2. Milestone 1: `h 1 (1 / (2 * lam))` (R1), `simp only [profit] at h1` (R2), `field_simp at h1` (R3),
    `linear_combination h1` (R4), `le_antisymm … (sq_nonneg _)` (R5), `pow_eq_zero_iff` (R6).
    Milestone 2: `field_simp` then `linarith` for `hβ` (R7), `rw [mmEff, hβ] at hm` (R8),
    `field_simp at hm` (R3). Milestone 3: `Real.sqrt_eq_iff_mul_self_eq` with `hS.le` (R9, R10).
    Milestone 4: `le_div_iff₀` (R12), `nlinarith [sq_nonneg …]` (R13). (1): `constructor` (R14),
    `rintro ⟨…⟩` (R15, R16), `unfold mmEff` (R17), `Real.sq_sqrt` (R18).
    (2): `obtain ⟨rfl, rfl⟩ := (kyle_eq_iff …).mp h` (R19); (3): `obtain ⟨hlam, hopt, -⟩ := h` (R19).
    (4): `obtain ⟨-, rfl⟩ := (kyle_eq_iff …).mp h` and the same for `h'` (R19), `Real.sqrt_lt_sqrt`
    (R20), `div_lt_div_of_pos_right` (R21), `div_lt_div_of_pos_left` (R22).
H3. Milestone 1: after `field_simp at h1`,
    `have hsq : (2 * lam * β - 1) ^ 2 ≤ 0 := by linear_combination h1`,
    `have hl := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hsq (sq_nonneg _))`, `linarith`.
    Milestone 3: `rw [Real.sqrt_eq_iff_mul_self_eq hS.le (by positivity)]; linear_combination -h4`.
    (1) mpr: `rintro ⟨rfl, rfl⟩`, then
    `refine ⟨by positivity, optimal_of_slope _ _ (by positivity) hb, ?_⟩`, `unfold mmEff`,
    `field_simp`, `rw [Real.sq_sqrt hS.le]`, `ring`.
    (3): `obtain ⟨hlam, hopt, -⟩ := h`, then `linear_combination (-S0 / 2) * hb` after `unfold postVar`.
    (4), first half: `have hS' : 0 < S0' := by linarith`, then
    `obtain ⟨-, rfl⟩ := (kyle_eq_iff S0' σu β' lam' hS' hσ).mp h'` after the same for `h`, then
    `exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt hS.le hlt) (by positivity)`.
-/
