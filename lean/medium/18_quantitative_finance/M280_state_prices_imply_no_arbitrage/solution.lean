/- M280 | State prices rule out arbitrage | 15-20 min | no-arbitrage, state prices, one-period market, Finset.mul_sum, Finset.sum_comm, simp only under ∑, Finset.sum_nonneg, Finset.sum_pos', rcases, linarith, mathlib
GOAL
  In a one-period market `M` over finitely many states `ω` (the MODEL below defines market,
  portfolio, cost, value and arbitrage), a state-price vector `ψ` gives each state a price
  `ψ ω > 0` today for 1 unit of money paid tomorrow in state `ω` only, and prices every asset:
  `M.price i = ∑ ω, ψ ω * M.payoff i ω` (`IsStatePrice M ψ`). Prove (a) every portfolio `θ` is
  priced the same way, `cost M θ = ∑ ω, ψ ω * value M θ ω`, and (b) the market has no arbitrage.

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M280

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
  · Here `Ω` is finite (`[Fintype Ω]`), so that sums `∑ ω, …` over all states make sense.
  · A state-price vector `ψ : Ω → ℝ` is strictly positive, and `ψ ω` is read as today's price
    of 1 unit of money paid tomorrow in state `ω` and nothing in any other state. `IsStatePrice M ψ`
    says that every asset is priced as the sum of its payoffs valued at these prices. Nothing
    requires `∑ ω, ψ ω` to be 1 (it is the price of a riskless unit, the discount factor).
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

/-- A state-price vector `ψ`: a strictly positive price `ψ ω` today for one unit of money paid
tomorrow in state `ω` only, such that every asset's price is the sum of its payoffs valued at
these state prices. -/
def IsStatePrice {Ω : Type} [Fintype Ω] {n : ℕ} (M : Market Ω n) (ψ : Ω → ℝ) : Prop :=
  (∀ ω, 0 < ψ ω) ∧ ∀ i, M.price i = ∑ ω, ψ ω * M.payoff i ω
-- END SPEC

/- SKELETON · cost_eq_state_price_value   (replace `sorry` with `by`, then these steps)
  1. Keep only the pricing half of `hψ` (positivity is not needed here):              R2
       hp : ∀ (i : Fin n), M.price i = ∑ ω, ψ ω * M.payoff i ω
  2. Unfold `cost` and `value`:                                                       R1
     Checkpoint: the goal is then `∑ i, θ i * M.price i = ∑ ω, ψ ω * ∑ i, θ i * M.payoff i ω`.
  3. In one `simp only`: replace each price by its state-price sum (`rw [hp]` cannot
     reach `M.price i` under `∑ i`), and push each outer factor into the inner sum:   R3, R4
     Checkpoint: the goal is then
       `∑ x, ∑ i, θ x * (ψ i * M.payoff x i) = ∑ x, ∑ i, ψ x * (θ i * M.payoff i x)`.
     Lean renamed the bound variables: on the left `x` is an asset and `i` a state,
     on the right `x` is a state and `i` an asset.
  4. Swap the order of summation on the left, so both sides sum over states outside:  R5
     Checkpoint: the goal is then
       `∑ y, ∑ x, θ x * (ψ y * M.payoff x y) = ∑ x, ∑ i, ψ x * (θ i * M.payoff i x)`.
  5. The terms now agree up to the order of the three factors:                        R6
-/
-- BEGIN SPEC
theorem cost_eq_state_price_value {Ω : Type} [Fintype Ω] {n : ℕ} (M : Market Ω n) (ψ : Ω → ℝ)
    (hψ : IsStatePrice M ψ) (θ : Fin n → ℝ) : cost M θ = ∑ ω, ψ ω * value M θ ω :=
-- END SPEC
  by
    obtain ⟨-, hp⟩ := hψ
    unfold cost value
    -- WHY: `rw [hp]` fails here: `M.price i` sits under `∑ i`, where `rw` cannot reach.
    simp only [hp, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]

/- SKELETON · state_prices_imply_no_arbitrage   (replace `sorry` with `by`, then these steps)
  1. Take a portfolio `θ` and assume it is an arbitrage:                              R7
     Checkpoint: the goal is then `False`, with `hθ : IsArbitrage M θ` in the context.
  2. Split `hθ` into its three parts:                                                 R8
       hc : cost M θ ≤ 0,   hv : ∀ (ω : Ω), 0 ≤ value M θ ω,
       hs : cost M θ < 0 ∨ ∃ ω, 0 < value M θ ω
  3. Price `θ` with the state prices: the first theorem, applied to `M ψ hψ θ`.
     Do this before step 4, which uses up `hψ`:                                       R9
       hlin : cost M θ = ∑ ω, ψ ω * value M θ ω
  4. Keep only the positivity half of `hψ`:                                           R2
       hpos : ∀ (ω : Ω), 0 < ψ ω
  5. Every term of the sum in `hlin` is ≥ 0:                                          R10
       hnn : ∀ ω ∈ Finset.univ, 0 ≤ ψ ω * value M θ ω
  6. Split `hs` into its two cases:                                                   R12
     goals: first `hneg : cost M θ < 0`, then `ω₀ : Ω` with `hω₀ : 0 < value M θ ω₀`.
  7. First goal: the sum is ≥ 0, then finish:                                         R11, R15
     Checkpoint: R11 adds `hsum : 0 ≤ ∑ i, ψ i * value M θ i`.
     Second goal: the term at `ω₀` is > 0, so the sum is > 0; then finish:            R13, R14, R15
     Checkpoint: R14 adds `hsum : 0 < ∑ i, ψ i * value M θ i`.
-/
-- BEGIN SPEC
theorem state_prices_imply_no_arbitrage {Ω : Type} [Fintype Ω] {n : ℕ} (M : Market Ω n)
    (ψ : Ω → ℝ) (hψ : IsStatePrice M ψ) : NoArbitrage M :=
-- END SPEC
  by
    intro θ hθ
    obtain ⟨hc, hv, hs⟩ := hθ
    -- WHY: before destructuring `hψ`, which removes it from the context.
    have hlin := cost_eq_state_price_value M ψ hψ θ
    obtain ⟨hpos, -⟩ := hψ
    have hnn : ∀ ω ∈ Finset.univ, 0 ≤ ψ ω * value M θ ω := fun ω _ => mul_nonneg (hpos ω).le (hv ω)
    rcases hs with hneg | ⟨ω₀, hω₀⟩
    · have hsum := Finset.sum_nonneg hnn
      linarith
    · -- WHY: the cost may be exactly 0 here; the strict part comes from the state ω₀.
      have hsum := Finset.sum_pos' hnn ⟨ω₀, Finset.mem_univ ω₀, mul_pos (hpos ω₀) hω₀⟩
      linarith

end M280

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (a) Both sides are the same double sum `θ i * ψ ω * M.payoff i ω` over assets `i` and states
    `ω`, added up in a different order. (b) By (a), an arbitrage's cost is a sum of terms
    `ψ ω * value M θ ω ≥ 0`; each side of the `∨` in `IsArbitrage` then contradicts `hlin`.
H2. (a) `obtain ⟨-, hp⟩ := hψ`, `unfold cost value`, `simp only [hp, Finset.mul_sum]` (R1–R4).
    (b) `intro θ hθ`, `obtain ⟨hc, hv, hs⟩ := hθ`, `have hlin := cost_eq_state_price_value M ψ hψ θ`,
    `obtain ⟨hpos, -⟩ := hψ` (R7, R8, R9, R2).
H3. (a) ends with `rw [Finset.sum_comm]` and `simp only [mul_left_comm]` (R5, R6).
    (b) `have hnn : ∀ ω ∈ Finset.univ, 0 ≤ ψ ω * value M θ ω := fun ω _ => mul_nonneg (hpos ω).le (hv ω)`,
    `rcases hs with hneg | ⟨ω₀, hω₀⟩`; goals: `have hsum := Finset.sum_nonneg hnn` then `linarith`,
    and `have hsum := Finset.sum_pos' hnn ⟨ω₀, Finset.mem_univ ω₀, mul_pos (hpos ω₀) hω₀⟩` then `linarith`.
-/
