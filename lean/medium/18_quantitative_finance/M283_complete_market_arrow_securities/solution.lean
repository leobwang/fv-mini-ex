/- M283 | Complete markets: unique state prices and Arrow securities | 20 min | complete market, state prices, Arrow securities, payoff matrix, Matrix.mulVec, vecMul, dotProduct, nonsing_inv_mul, mul_nonsing_inv, Pi.single portfolios, by_contra, mathlib
GOAL
  A market with `n` states and `n` assets is complete when its payoff matrix `A` (`A i ω` is what
  asset `i` pays in state `ω`) is invertible: `IsUnit A.det`, its determinant is nonzero. A vector
  `ψ : Fin n → ℝ` prices the assets when `M.price i = ∑ ω, ψ ω * M.payoff i ω` for every asset `i`
  (`ψ ω` is today's price of 1 paid in state `ω` only). Prove (1) in a complete market at most one
  `ψ` prices the assets; (2) if moreover there is no arbitrage, `A⁻¹ *ᵥ M.price` (the inverse
  matrix times the price vector) prices the assets and is strictly positive: a state-price vector.

GUIDE
  Entries R1–R25: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M283

open Matrix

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
  This problem adds:
  · A state-price vector `ψ` is strictly positive, and `ψ ω` is read as today's price of 1 unit
    of money paid tomorrow in state `ω` and nothing in any other state. `IsStatePrice M ψ` says
    that every asset is priced as the sum of its payoffs valued at these prices (the topic's
    frozen notion, as in M280).
  · The square market: as many states as assets (`Ω = Fin n`). Its payoff matrix is
    `A : Matrix (Fin n) (Fin n) ℝ` with `M.payoff i ω = A i ω` (row = asset, column = state). The
    market is complete when `A` is invertible, `IsUnit A.det`; then every payoff profile tomorrow
    is the value of exactly one portfolio.
  · The Arrow security for state `ω` pays 1 in state `ω` and 0 in every other state.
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

/- SKELETON · state_prices_unique   (replace `sorry` with `by`, then these steps)
  1. The pricing equation in matrix form, as a `have`:
       hpr : ∀ φ i, ∑ ω, φ ω * M.payoff i ω = (A *ᵥ φ) i
     proof: `intro φ i`, then `simp` with R1, `hA` and R2:                        R3, R1, R2
       Checkpoint: without R2 it stops at `∑ x, φ x * A i x = ∑ x, A i x * φ x`.
  2. Both vectors solve the same linear system, as two `have`s:
       h1 : A *ᵥ ψ = M.price        h1' : A *ᵥ ψ' = M.price
     proof of each: equality of functions, then `rw [hψ i, hpr]`:                    R4
  3. Multiply both sides by `A⁻¹`:
       h2 : A⁻¹ *ᵥ (A *ᵥ ψ) = A⁻¹ *ᵥ (A *ᵥ ψ')         proof: rw [h1, h1']
  4. Simplify `h2`: R6 twice, then R7 with `hdet`:                                 R5, R6, R7
       Checkpoint: `h2` is then `1 *ᵥ ψ = 1 *ᵥ ψ'`.
     Then R9 twice, and `h2` is the goal:                                         R5, R9
-/
-- BEGIN SPEC
theorem state_prices_unique {n : ℕ} (M : Market (Fin n) n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i ω, M.payoff i ω = A i ω) (hdet : IsUnit A.det) (ψ ψ' : Fin n → ℝ)
    (hψ : ∀ i, M.price i = ∑ ω, ψ ω * M.payoff i ω)
    (hψ' : ∀ i, M.price i = ∑ ω, ψ' ω * M.payoff i ω) : ψ = ψ' :=
-- END SPEC
  by
    -- WHY: the sum has `ψ ω * A i ω`, while `A *ᵥ ψ` has `A i ω * ψ ω`; `mul_comm` matches them.
    have hpr : ∀ φ i, ∑ ω, φ ω * M.payoff i ω = (A *ᵥ φ) i := by
      intro φ i
      simp [mulVec, dotProduct, hA, mul_comm]
    have h1 : A *ᵥ ψ = M.price := by
      ext i
      rw [hψ i, hpr]
    have h1' : A *ᵥ ψ' = M.price := by
      ext i
      rw [hψ' i, hpr]
    have h2 : A⁻¹ *ᵥ (A *ᵥ ψ) = A⁻¹ *ᵥ (A *ᵥ ψ') := by
      rw [h1, h1']
    rw [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul A hdet] at h2
    rw [one_mulVec, one_mulVec] at h2
    exact h2

/- SKELETON · complete_market_state_price   (replace `sorry` with `by`, then these steps)
  1. The same `hpr` as in `state_prices_unique` (a `have` belongs to one proof only):  R3, R1, R2
  2. Split `IsStatePrice` into its two parts:                                         R10
       Checkpoint: the goals are then `0 < (A⁻¹ *ᵥ M.price) ω` and
         `M.price i = ∑ ω, (A⁻¹ *ᵥ M.price) ω * M.payoff i ω`.
  3. First goal. The Arrow security for `ω` is the portfolio `Pi.single ω 1 ᵥ* A⁻¹`
     (row `ω` of `A⁻¹`). Its cost and its value, as two `have`s:
       hcost : cost M (Pi.single ω 1 ᵥ* A⁻¹) = (A⁻¹ *ᵥ M.price) ω
       hval  : ∀ ω', value M (Pi.single ω 1 ᵥ* A⁻¹) ω' = if ω' = ω then 1 else 0
     hcost: write `cost` as a dot product, then R12 right to left, R13, R14:
                                                                     R11 → R12 → R13 → R14
       Checkpoint: after R12 the goal is `Pi.single ω 1 ⬝ᵥ A⁻¹ *ᵥ M.price = (A⁻¹ *ᵥ M.price) ω`.
     hval: `intro ω'`; write `value` as a `vecMul`, then R17, R7, R18, R19:
                                                         R3, R15, R16 → R17 → R7 → R18 → R19
       Checkpoint: before R19 the goal is `Pi.single ω 1 ω' = if ω' = ω then 1 else 0`.
  4. Suppose not; restate `h` as `h : (A⁻¹ *ᵥ M.price) ω ≤ 0`:                      R20, R21
  5. The Arrow security would be an arbitrage: use `hM` at it:                        R22
     Checkpoint: the goal is then `IsArbitrage M (Pi.single ω 1 ᵥ* A⁻¹)`.
  6. Split `IsArbitrage`. The cost may be exactly 0, so take the right side of the `∨`,
     with witness `ω`:                                                                R23
     goals: `rw [hcost]`, `rw [hval]`, `rw [hval]`; then `exact h`, R24, R25.
  7. Second goal: `rw [hpr]`, then R6, R8 with `hdet`, R9:                          R6, R8, R9
     Checkpoint: after `rw [hpr]` the goal is `M.price i = (A *ᵥ A⁻¹ *ᵥ M.price) i`.
-/
-- BEGIN SPEC
theorem complete_market_state_price {n : ℕ} (M : Market (Fin n) n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i ω, M.payoff i ω = A i ω) (hdet : IsUnit A.det) (hM : NoArbitrage M) :
    IsStatePrice M (A⁻¹ *ᵥ M.price) :=
-- END SPEC
  by
    have hpr : ∀ φ i, ∑ ω, φ ω * M.payoff i ω = (A *ᵥ φ) i := by
      intro φ i
      simp [mulVec, dotProduct, hA, mul_comm]
    refine ⟨fun ω => ?_, fun i => ?_⟩
    · -- WHY: `Pi.single ω 1 ᵥ* A⁻¹` is row `ω` of `A⁻¹`: the portfolio that pays 1 in state `ω` only.
      have hcost : cost M (Pi.single ω 1 ᵥ* A⁻¹) = (A⁻¹ *ᵥ M.price) ω := by
        have e : cost M (Pi.single ω 1 ᵥ* A⁻¹) = (Pi.single ω 1 ᵥ* A⁻¹) ⬝ᵥ M.price := rfl
        rw [e, ← dotProduct_mulVec]
        rw [single_dotProduct, one_mul]
      have hval : ∀ ω', value M (Pi.single ω 1 ᵥ* A⁻¹) ω' = if ω' = ω then 1 else 0 := by
        intro ω'
        have e : value M (Pi.single ω 1 ᵥ* A⁻¹) ω' = (Pi.single ω 1 ᵥ* A⁻¹ ᵥ* A) ω' := by
          simp only [value, hA]
          rfl
        rw [e, vecMul_vecMul, nonsing_inv_mul A hdet, vecMul_one]
        rw [Pi.single_apply]
      by_contra h
      rw [not_lt] at h
      apply hM (Pi.single ω 1 ᵥ* A⁻¹)
      -- WHY: the cost may be exactly 0, so the strict part must come from the state ω.
      refine ⟨?_, fun ω' => ?_, Or.inr ⟨ω, ?_⟩⟩
      · rw [hcost]; exact h
      · rw [hval]; positivity
      · rw [hval]; simp
    · rw [hpr]
      rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]

end M283

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Translate the sums into matrix-vector products first (`hpr`). Then (1) is "multiply
    `A *ᵥ ψ = A *ᵥ ψ'` by `A⁻¹`", and the second half of (2) is "`A *ᵥ (A⁻¹ *ᵥ p) = p`".
    For positivity: if a state price were `≤ 0`, the Arrow security would be an arbitrage.
H2. `hpr`: `simp [mulVec, dotProduct, hA, mul_comm]` (R1, R2). The inverse: `mulVec_mulVec`,
    `nonsing_inv_mul A hdet` or `mul_nonsing_inv A hdet`, `one_mulVec` (R6–R9). The Arrow
    security `Pi.single ω 1 ᵥ* A⁻¹` costs `(A⁻¹ *ᵥ M.price) ω` (R11–R14) and pays
    `if ω' = ω then 1 else 0` (R15–R19). Then build the arbitrage as in M277 (R20–R23).
H3. In hcost, `have e : cost M θ = θ ⬝ᵥ M.price := rfl` (θ is the Arrow security), then
    `rw [e, ← dotProduct_mulVec, single_dotProduct, one_mul]`. In hval,
    `have e : value M θ ω' = (θ ᵥ* A) ω' := by simp only [value, hA]; rfl`, then
    `rw [e, vecMul_vecMul, nonsing_inv_mul A hdet, vecMul_one, Pi.single_apply]`.
    After `refine ⟨?_, fun ω' => ?_, Or.inr ⟨ω, ?_⟩⟩`: `rw [hcost]; exact h`,
    `rw [hval]; positivity`, `rw [hval]; simp`.
-/
