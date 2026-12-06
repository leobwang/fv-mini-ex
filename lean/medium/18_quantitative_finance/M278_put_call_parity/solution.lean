/- M278 | Put-call parity from no-arbitrage | 15-20 min | no-arbitrage, one-period market, options, put-call parity, ![..] portfolios, let, Fin.sum_univ_four, le_total, max_eq_left, field_simp, linear_combination, by_contra, linarith, mathlib
GOAL
  A market has four assets: a bond that costs 1 today and pays `1 + r` tomorrow (`r` is the riskless
  rate, `-1 < r`), a stock that costs `S0` today and pays `S ω` tomorrow in state `ω`, a European
  call with strike `K` costing `C` (it pays `callPayoff K (S ω) = max (S ω - K) 0`), and a European
  put with strike `K` costing `P` (it pays `putPayoff K (S ω) = max (K - S ω) 0`). If this market has
  no arbitrage (the MODEL below defines it), prove put-call parity: `C - P = S0 - K / (1 + r)`.

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M278

/- MODEL: a one-period frictionless market (the frozen block of topic 18).
  · `Ω` is the set of states of the world tomorrow (any type; no probabilities are needed here).
    The `n` assets are numbered by `Fin n`.
  · Asset `i` costs `M.price i` today and pays `M.payoff i ω` tomorrow in state `ω`. Prices and
    payoffs are real numbers of any sign. No floats.
  · A portfolio `θ : Fin n → ℝ` holds `θ i` units of asset `i`: fractional, negative for a short
    sale. No transaction costs, no bid-ask spread, no position limits.
  · `cost M θ` is what `θ` costs today; `value M θ ω` is what it pays tomorrow in state `ω`.
  · An arbitrage costs at most 0 today, never pays a negative amount, and is strictly good
    somewhere: its cost is negative, or it pays a positive amount in some state.
  · `NoArbitrage M`: no portfolio is an arbitrage.
  · This problem: `parityMarket r K S S0 C P` has the assets in the frozen order bond (index 0),
    stock (1), call (2), put (3). Both options are European, have the same strike `K`, and expire
    tomorrow, when they pay their payoff at the stock price `S ω`. Lending at `r` means buying
    bonds; `-1 < r` keeps `1 + r` positive. (No arbitrage alone would force it: if `r ≤ -1`,
    selling one bond short costs -1 and pays `-(1 + r) ≥ 0`. It is assumed to keep the proof short.)
-/

-- BEGIN SPEC
/-- A one-period market: `n` assets indexed by `Fin n`, and a type `Ω` of states of the world.
Asset `i` costs `price i` today and pays `payoff i ω` tomorrow if state `ω` occurs. -/
structure Market (Ω : Type) (n : ℕ) where
  price : Fin n → ℝ
  payoff : Fin n → Ω → ℝ

/-- What the portfolio `θ` costs today. It holds `θ i` units of asset `i` (negative: short). -/
def cost {Ω : Type} {n : ℕ} (M : Market Ω n) (θ : Fin n → ℝ) : ℝ :=
  ∑ i, θ i * M.price i

/-- What the portfolio `θ` pays tomorrow in state `ω`. -/
def value {Ω : Type} {n : ℕ} (M : Market Ω n) (θ : Fin n → ℝ) (ω : Ω) : ℝ :=
  ∑ i, θ i * M.payoff i ω

/-- An arbitrage: it costs at most nothing today, never pays a negative amount, and either costs
strictly less than nothing or pays a positive amount in some state. -/
def IsArbitrage {Ω : Type} {n : ℕ} (M : Market Ω n) (θ : Fin n → ℝ) : Prop :=
  cost M θ ≤ 0 ∧ (∀ ω, 0 ≤ value M θ ω) ∧ (cost M θ < 0 ∨ ∃ ω, 0 < value M θ ω)

/-- The market is arbitrage-free: no portfolio is an arbitrage. -/
def NoArbitrage {Ω : Type} {n : ℕ} (M : Market Ω n) : Prop :=
  ∀ θ, ¬ IsArbitrage M θ
-- END SPEC

-- BEGIN SPEC
/-- A European call with strike `K` pays `max (S - K) 0` at expiry, when the stock price is `S`:
the right to buy one share at `K`. -/
def callPayoff (K S : ℝ) : ℝ := max (S - K) 0

/-- A European put with strike `K` pays `max (K - S) 0` at expiry: the right to sell one share
at `K`. -/
def putPayoff (K S : ℝ) : ℝ := max (K - S) 0

/-- Bond (price 1, pays `1 + r`), stock (price `S0`, pays `S ω`), and a call and a put on the
stock with strike `K` (prices `C` and `P`). -/
def parityMarket {Ω : Type} (r K : ℝ) (S : Ω → ℝ) (S0 C P : ℝ) : Market Ω 4 where
  price := ![1, S0, C, P]
  payoff := ![fun _ => 1 + r, S, fun ω => callPayoff K (S ω), fun ω => putPayoff K (S ω)]
-- END SPEC

/- SKELETON · put_call_parity   (replace `sorry` with `by`, then these steps)
  1. Two facts first:
       hr1  : 1 + r ≠ 0                                                        R1
       hpay : ∀ x, callPayoff K x - putPayoff K x = x - K       R2 → R3 → R4 → R5, R6, ring
     (hpay is E154's identity: unfold both payoffs, split on which of `K`, `x` is larger, then
     remove both `max` in the order they appear.)
       Checkpoint: in the first case the goal is then `max (x - K) 0 - max (K - x) 0 = x - K`.
  2. Name a family of portfolios, one entry per asset in the frozen order bond, stock, call, put
     (fill in the four entries):
       let θ : ℝ → Fin 4 → ℝ := fun s => ![_, _, _, _]                         R7
     `θ s` must pay 0 in every state and cost `s * (C - P - S0 + K / (1 + r))` (hcost below).
     Since `cost` multiplies each entry by that asset's price, each entry is the coefficient of
     that price in the cost (the bond's price is 1). Write the bond's entry as `s * (…)`, so that
     the checkpoints below match.
  3. The cost and the value of `θ s`, for every `s`, as two `have`s:
       hcost : ∀ s : ℝ, cost (parityMarket r K S S0 C P) (θ s)
                 = s * (C - P - S0 + K / (1 + r))
       hval  : ∀ (s : ℝ) (ω : Ω), value (parityMarket r K S S0 C P) (θ s) ω = 0
     hcost: `simp` with every name it must unfold (`θ` is one of them), then `ring`:
                                                                               R2, R8, R9
       Checkpoint: without `θ` in the `simp` list it stops at
         `θ s 0 + θ s 1 * S0 + θ s 2 * C + θ s 3 * P = s * (C - P - S0 + K / (1 + r))`.
     hval: the same `simp`, then clear the division (it needs `hr1`), then use `hpay` at the
     stock price, multiplied by `s`:                                     R2, R8, R9, R10, R11
       Checkpoint: after R10 the goal is
         `s * (K + -S ω + callPayoff K (S ω) + -putPayoff K (S ω)) = 0`.
  4. No `θ s` costs less than nothing:
       key : ∀ s : ℝ, 0 ≤ s * (C - P - S0 + K / (1 + r))
     suppose not, and restate `h` with `not_le`:                               R2, R12, R13
       Checkpoint: the goal is then `False`, with `h : s * (C - P - S0 + K / (1 + r)) < 0`.
     use `hM` at `θ s`:                                                        R14
       Checkpoint: the goal is then `IsArbitrage (parityMarket r K S S0 C P) (θ s)`.
     split it; `θ s` pays 0 everywhere, so only one side of the `∨` can hold:  R15
     goals: `rw [hcost]`, `rw [hval]`, `rw [hcost]`; then finish the goals that `rw` leaves.
  5. Finish: pick two values of `s` in `key` that together force the cost to be 0:   R16
-/
-- BEGIN SPEC
theorem put_call_parity {Ω : Type} (r K : ℝ) (S : Ω → ℝ) (S0 C P : ℝ) (hr : -1 < r)
    (hM : NoArbitrage (parityMarket r K S S0 C P)) : C - P = S0 - K / (1 + r) :=
-- END SPEC
  by
    have hr1 : 1 + r ≠ 0 := by linarith
    -- WHY: E154's identity; `ring` cannot see through `max`, so split on `le_total` first.
    have hpay : ∀ x, callPayoff K x - putPayoff K x = x - K := by
      intro x
      unfold callPayoff putPayoff
      rcases le_total K x with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
    -- WHY: for s = 1: lend K / (1 + r), short one share, long the call, short the put. It pays
    -- (K - S ω) + (S ω - K) = 0 in every state; s = -1 is the opposite position.
    let θ : ℝ → Fin 4 → ℝ := fun s => ![s * (K / (1 + r)), -s, s, -s]
    have hcost : ∀ s : ℝ, cost (parityMarket r K S S0 C P) (θ s)
        = s * (C - P - S0 + K / (1 + r)) := by
      intro s
      simp [θ, cost, parityMarket, Fin.sum_univ_four]
      ring
    have hval : ∀ (s : ℝ) (ω : Ω), value (parityMarket r K S S0 C P) (θ s) ω = 0 := by
      intro s ω
      simp [θ, value, parityMarket, Fin.sum_univ_four]
      -- WHY: `field_simp` cancels `K / (1 + r) * (1 + r)` only because `hr1` is in context.
      field_simp
      linear_combination s * hpay (S ω)
    have key : ∀ s : ℝ, 0 ≤ s * (C - P - S0 + K / (1 + r)) := by
      intro s
      by_contra h
      rw [not_le] at h
      apply hM (θ s)
      refine ⟨?_, fun ω => ?_, Or.inl ?_⟩
      · rw [hcost]; linarith
      · rw [hval]
      · rw [hcost]; linarith
    -- WHY: s = 1 and s = -1 are the portfolio and its opposite; together they force cost 0.
    linarith [key 1, key (-1)]

end M278

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Long call + short put pays `S ω - K` in every state (E154). So does "one share, minus
    `K / (1 + r)` bonds". A portfolio holding the first and short the second pays 0 everywhere:
    if its price were not 0, it or its opposite would be an arbitrage. Scale it by `s` to cover
    both at once.
H2. `let θ : ℝ → Fin 4 → ℝ := fun s => ![s * (K / (1 + r)), -s, s, -s]` (R7). Its cost:
    `simp` with `θ`, `cost`, `parityMarket`, `Fin.sum_univ_four`, then `ring` (R8, R9). Its value
    0: the same `simp`, `field_simp` and `linear_combination` (R10, R11). Then show the cost is
    never negative (R12–R15).
H3. hval: `simp [θ, value, parityMarket, Fin.sum_univ_four]`, `field_simp`,
    `linear_combination s * hpay (S ω)`. key: `by_contra h`, `rw [not_le] at h`,
    `apply hM (θ s)`, `refine ⟨?_, fun ω => ?_, Or.inl ?_⟩`. End: `linarith [key 1, key (-1)]`.
-/
