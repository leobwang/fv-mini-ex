/- M281 | The one-step binomial model is arbitrage-free iff d < 1 + r < u | 15-20 min | no-arbitrage, one-step binomial model, Iff, by_contra, explicit arbitrage portfolios, Bool cases, rintro, rcases, risk-neutral certificate, mul_pos, nlinarith, mathlib
GOAL
  In the one-step binomial market `binom S0 u d r` (MODEL below: a bond that costs 1 today and pays
  `1 + r` tomorrow, and a stock that costs `S0` today and pays `u * S0` in the up state, `d * S0`
  in the down state), assume `0 < S0`, `-1 < r` and `d < u`. Prove that the market has no
  arbitrage iff `d < 1 + r` and `1 + r < u`: the bond's gross return `1 + r` lies strictly between
  the stock's down and up gross returns `d` and `u`.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M281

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
  · The one-step binomial market `binom S0 u d r` has two states, `true` = up and `false` = down,
    and two assets, bond first. Asset 0, the bond, costs 1 and pays `1 + r` in both states (`r` is
    the riskless rate per period, `-1 < r`). Asset 1, the stock, costs `S0 > 0` and pays `u * S0`
    up and `d * S0` down: `u` and `d` are the gross up and down factors, `d < u`.
  · Holding `θ 0` bonds is lending `θ 0` (borrowing when `θ 0 < 0`).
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
/-- The one-step binomial market over two states (`true` = up, `false` = down). Asset 0 is a bond:
price 1, pays `1 + r` in both states. Asset 1 is a stock: price `S0`, pays `u * S0` up and
`d * S0` down. -/
def binom (S0 u d r : ℝ) : Market Bool 2 where
  price := ![1, S0]
  payoff := ![fun _ => 1 + r, fun b => if b then u * S0 else d * S0]
-- END SPEC

/- SKELETON · binomial_no_arbitrage_iff   (replace `sorry` with `by`, then these steps)
  1. Split the `↔` into its two directions (goals `mp` and `mpr`):                          R1
  (→) No arbitrage gives both inequalities.
  2. Assume `hM : NoArbitrage (binom S0 u d r)`, then split the `∧`:          R2, constructor
  3. `d < 1 + r`. Suppose not; restate `h` as `h : 1 + r ≤ d`:                          R3, R4
  4. Then "borrow `S0`, buy one share" would be an arbitrage: use `hM` at `![-S0, 1]`:      R5
     Checkpoint: the goal is then `IsArbitrage (binom S0 u d r) ![-S0, 1]`.
  5. Split `IsArbitrage`. The cost is exactly 0, so take the right side of the `∨`, with
     the up state `true` as witness:                                                      R6
  6. goals: cost `≤ 0`:   `simp` with `cost` and `binom` closes it;                         R7
            every state:  R8, then in each case `simp` with `value` and `binom`, then R9;
            state `true`: `simp` with `value` and `binom`, then R9.                    R7, R8, R9
     Checkpoint: after the `simp` in the `true` case of "every state", the goal is
       `S0 * (1 + r) ≤ u * S0`.
  7. `1 + r < u`: steps 3–6 again, with `h : u ≤ 1 + r`, the portfolio `![S0, -1]`
     ("short one share, lend `S0`") and the down state `false` as witness.         R3–R9
  (←) The inequalities rule out every arbitrage.
  8. Name both inequalities, a portfolio `θ`, and the three parts of `IsArbitrage`:         R10
     Checkpoint: the goal is then `False`, with
       hc   : cost (binom S0 u d r) θ ≤ 0
       hv   : ∀ (ω : Bool), 0 ≤ value (binom S0 u d r) θ ω
       hpos : cost (binom S0 u d r) θ < 0 ∨ ∃ ω, 0 < value (binom S0 u d r) θ ω
  9. The risk-neutral certificate: positive weights on the two payoffs give a positive
     multiple of the cost. The weights are `q * (u - d) = 1 + r - d` and
     `(1 - q) * (u - d) = u - (1 + r)`, where `q = (1 + r - d) / (u - d)` is the risk-neutral
     probability of the up state (E155):
       key : (1 + r - d) * value (binom S0 u d r) θ true
               + (u - (1 + r)) * value (binom S0 u d r) θ false
               = (u - d) * (1 + r) * cost (binom S0 u d r) θ
     proof: `simp` with `cost`, `value` and `binom`, then `ring`.                   R7, W2
     Checkpoint: after the `simp` the goal is
       `(1 + r - d) * (θ 0 * (1 + r) + θ 1 * (u * S0))
          + (u - (1 + r)) * (θ 0 * (1 + r) + θ 1 * (d * S0)) =
        (u - d) * (1 + r) * (θ 0 + θ 1 * S0)`.
 10. The multiple is positive:  hk : 0 < (u - d) * (1 + r)                                 R11
 11. Both payoffs are `≥ 0`, as two facts `h1` (state `true`) and `h2` (state `false`):     R12
 12. Split `hpos` into its two cases:                                                     R13
     goals: cost `< 0`:        R9;
            some state `ω` pays a positive amount: R8 on `ω`, then R9 in each case.
     (`nlinarith` treats `cost …` and each `value …` as unknowns of their own, and `key` is the
     only fact linking them: it needs all of `key`, `hk`, `h1` and `h2`, and fails without any
     one of them.)
-/
-- BEGIN SPEC
theorem binomial_no_arbitrage_iff (S0 u d r : ℝ) (hS0 : 0 < S0) (hr : -1 < r) (hdu : d < u) :
    NoArbitrage (binom S0 u d r) ↔ d < 1 + r ∧ 1 + r < u :=
-- END SPEC
  by
    constructor
    · intro hM
      constructor
      · by_contra h
        rw [not_lt] at h
        -- WHY: borrow S0 and buy one share; it costs exactly 0, so the strict part is a state.
        apply hM ![-S0, 1]
        refine ⟨?_, fun ω => ?_, Or.inr ⟨true, ?_⟩⟩
        · simp [cost, binom]
        · cases ω
          · simp [value, binom]
            nlinarith
          · simp [value, binom]
            nlinarith
        · simp [value, binom]
          nlinarith
      · by_contra h
        rw [not_lt] at h
        apply hM ![S0, -1]
        refine ⟨?_, fun ω => ?_, Or.inr ⟨false, ?_⟩⟩
        · simp [cost, binom]
        · cases ω
          · simp [value, binom]
            nlinarith
          · simp [value, binom]
            nlinarith
        · simp [value, binom]
          nlinarith
    · rintro ⟨hd, hu⟩ θ ⟨hc, hv, hpos⟩
      -- WHY: the weights are q * (u - d) and (1 - q) * (u - d) with q = (1 + r - d) / (u - d),
      -- both positive: a division-free form of "the risk-neutral expectation of the payoff is
      -- (1 + r) times the cost". nlinarith sees cost and value as opaque; key links them.
      have key : (1 + r - d) * value (binom S0 u d r) θ true
          + (u - (1 + r)) * value (binom S0 u d r) θ false
          = (u - d) * (1 + r) * cost (binom S0 u d r) θ := by
        simp [cost, value, binom]
        ring
      have hk : 0 < (u - d) * (1 + r) := mul_pos (by linarith) (by linarith)
      have h1 := hv true
      have h2 := hv false
      rcases hpos with hneg | ⟨ω, hω⟩
      · nlinarith
      · cases ω <;> nlinarith

end M281

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (→) is by contradiction twice: if `1 + r ≤ d`, borrowing to buy the stock never loses and
    gains in the up state; if `u ≤ 1 + r`, shorting the stock to lend never loses and gains in the
    down state. (←): weight the two payoffs by `1 + r - d > 0` and `u - (1 + r) > 0`; the weighted
    sum is `(u - d) * (1 + r)` times the cost, so cost `≤ 0` and payoffs `≥ 0` leave no room (R9).
H2. (→): `constructor`, `intro hM`, `constructor`, then `by_contra h; rw [not_lt] at h` and
    `apply hM ![-S0, 1]` (R3–R5); the other half uses `![S0, -1]`. (←): `rintro ⟨hd, hu⟩ θ
    ⟨hc, hv, hpos⟩` (R10), then the `have`s of steps 9–11 and `rcases hpos with hneg | ⟨ω, hω⟩`.
H3. (→): `refine ⟨?_, fun ω => ?_, Or.inr ⟨true, ?_⟩⟩`, then `simp [cost, binom]`;
    `cases ω`, `simp [value, binom]`, `nlinarith` in each case; `simp [value, binom]`, `nlinarith`.
    (←): `key` by `simp [cost, value, binom]` then `ring`;
    `hk := mul_pos (by linarith) (by linarith)`, `h1 := hv true`, `h2 := hv false`; after the
    `rcases`, `nlinarith` in the first case and `cases ω <;> nlinarith` in the second.
-/
