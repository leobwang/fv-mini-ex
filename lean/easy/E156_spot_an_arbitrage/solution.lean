/- E156 | Spot an arbitrage | 3 min | structure, one-period market, Or.inr with a witness, Bool cases, ![..], Fin.sum_univ_two, norm_num, mathlib
GOAL
  A one-period `Market Ω n` has `n` assets (indexed by `Fin n`) and a type `Ω` of states: asset `i`
  costs `price i` today and pays `payoff i ω` tomorrow in state `ω`. A portfolio `θ : Fin n → ℝ`
  holds `θ i` units of asset `i` (negative = short). `cost M θ = ∑ i, θ i * price i` and
  `value M θ ω = ∑ i, θ i * payoff i ω`. `IsArbitrage M θ`: cost ≤ 0, value ≥ 0 in every state, and
  cost < 0 or value > 0 in some state. `NoArbitrage M`: no `θ` is an arbitrage. In `bondStock`
  (states `true` = up, `false` = down; a bond at price 1 paying 1, a stock at price 100 paying 105 up
  and 101 down), prove that borrowing 100 to buy one share, `![-100, 1]`, is an arbitrage, so the
  market is not arbitrage-free.
  Two sittings are possible: first check the portfolio (`spot_an_arbitrage`), then conclude about the market
  (`bondStock_not_noArbitrage`), which uses that result.

GUIDE
  Entries R1–R11: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E156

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
/-- Two assets over two states (`true` = up, `false` = down). Asset 0 is a bond with rate `r = 0`:
price 1, pays 1 in both states. Asset 1 is a stock: price 100, pays 105 up and 101 down. -/
def bondStock : Market Bool 2 where
  price := ![1, 100]
  payoff := ![fun _ => 1, fun b => if b then 105 else 101]
-- END SPEC

/- SKELETON · spot_an_arbitrage
  1. (optional) See the three conditions:                                   R1
  2. Split into three goals; for the last `∨` take the right side, with
     the state `true` as the witness (the cost is 0, not < 0):              R2
  3. Cost goal: unfold `cost` and `bondStock`, sum over `Fin 2`, read the
     vector entries, finish the numbers (one `norm_num [...]` does all):    R3 → R4 → R5 → R9
  4. Payoff goal `∀ ω`: name the state, split on it, then in each case
     as in step 3, plus the `if` on the state:                              R6, R7, R3 → R4 → R5 → R8 → R9
  5. Payoff goal at `true`: as in step 4, without the split:                R3 → R4 → R5 → R8 → R9
-/
-- BEGIN SPEC
theorem spot_an_arbitrage : IsArbitrage bondStock ![-100, 1] :=
-- END SPEC
  by
    unfold IsArbitrage
    -- WHY: the cost is exactly 0, so `Or.inl` would leave the false goal `cost < 0`.
    refine ⟨?_, ?_, Or.inr ⟨true, ?_⟩⟩
    · norm_num [cost, bondStock]
    · intro b
      cases b <;> norm_num [value, bondStock]
    · norm_num [value, bondStock]

/- SKELETON · bondStock_not_noArbitrage
  1. `¬ A` means `A → False`: assume the market is arbitrage-free:          R10
  2. Apply that assumption to the portfolio and to `spot_an_arbitrage`:     R11
-/
-- BEGIN SPEC
theorem bondStock_not_noArbitrage : ¬ NoArbitrage bondStock :=
-- END SPEC
  by
    intro h
    exact h ![-100, 1] spot_an_arbitrage

end E156

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The portfolio costs `-100 * 1 + 1 * 100 = 0` today and pays `-100 + 105 = 5` up and
    `-100 + 101 = 1` down. So the cost is not `< 0`: which side of the final `∨` holds, and in which
    state?
H2. `refine ⟨?_, ?_, Or.inr ⟨true, ?_⟩⟩` (R2). Each goal is plain numbers once `cost` or `value`,
    `bondStock` and the sum over `Fin 2` are unfolded (R3, R4, R5); `norm_num` takes those names as
    extra lemmas (R9). For `∀ ω`, use `intro b` and `cases b` first (R6, R7). Part 2: `NoArbitrage
    bondStock` says that every `θ` fails to be an arbitrage.
H3. `norm_num [cost, bondStock]` for the cost; `intro b; cases b <;> norm_num [value, bondStock]`
    for `∀ ω`; `norm_num [value, bondStock]` at `true`. Part 2: `intro h`, then
    `exact h ![-100, 1] spot_an_arbitrage`.
-/
