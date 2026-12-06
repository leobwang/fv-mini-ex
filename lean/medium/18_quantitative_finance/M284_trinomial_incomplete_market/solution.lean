/- M284 | Trinomial model: many risk-neutral measures, an interval of prices | 15-20 min | incomplete market, trinomial model, state prices, risk-neutral probabilities, call options, Fin.sum_univ_three, ![…] vectors, funext, fin_cases, rintro rfl patterns, Set.ext, Set.mem_Ioo, linarith, mathlib
GOAL
  The market `trinomial` has a bond (price 1 today, pays 1 tomorrow: interest rate 0) and a stock
  (price 100 today, worth `S1 ω` = 120, 100 or 80 tomorrow in state `ω` = 0, 1, 2). Prove
  (1) its state-price vectors `q` (`IsStatePrice`; here they are the risk-neutral probabilities) are
  exactly `![t, 1 - 2 * t, t]` with `0 < t < 1/2`: there are many, not one; (2) the prices
  `∑ ω, q ω * callPayoff 100 (S1 ω)` they give a call with strike 100 (it pays
  `max (S1 ω - 100) 0`) fill the open interval `Set.Ioo 0 10 = {c | 0 < c ∧ c < 10}`.
BANNED: grind, try?

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M284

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
  · A state-price vector `ψ : Ω → ℝ` (`Ω` finite) is strictly positive, and `ψ ω` is read as
    today's price of 1 unit of money paid tomorrow in state `ω` and nothing in any other state.
    `IsStatePrice M ψ` says that every asset is priced as the sum of its payoffs valued at these
    prices. By M280 a state-price vector rules out arbitrage.
  · The trinomial market: three states `0, 1, 2` (up, middle, down). Asset 0 is the bond, asset 1
    the stock. The bond pays 1 in every state, so the rate is r = 0 and its pricing equation reads
    `∑ ω, q ω = 1`: a state-price vector is a probability with every weight positive, under which
    the stock's expected price tomorrow is today's price 100 (a risk-neutral measure).
  · A European call with strike `K` pays `callPayoff K s = max (s - K) 0` tomorrow when the stock
    ends at `s`. Pricing it with a state-price vector `q` of the bond and stock gives a price at
    which the call can be added without creating an arbitrage. With three states and only two
    assets the market is incomplete: `q` is not unique, so the call has a range of such prices.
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

/-- The payoff of a call with strike `K` when the stock ends at price `S`. -/
def callPayoff (K S : ℝ) : ℝ := max (S - K) 0

/-- The stock's price tomorrow in the states up (0), middle (1) and down (2). -/
def S1 : Fin 3 → ℝ := ![120, 100, 80]

/-- The trinomial market: the bond (asset 0) costs 1 and pays 1 in every state; the stock
(asset 1) costs 100 and pays `S1 ω`. -/
def trinomial : Market (Fin 3) 2 where
  price := ![1, 100]
  payoff := ![fun _ => 1, S1]
-- END SPEC

/- SKELETON · trinomial_state_prices   (replace `sorry` with `by`, then these steps)
  1. Split the `↔` into its two directions:                                             R1
  2. (→) Unpack `IsStatePrice` into `hpos` and `hprice`:                                R2
     Take the bond's and the stock's pricing equations, `hb := hprice 0`, `hs := hprice 1`: R3
     Evaluate both with one `simp … at hb hs`, naming the market, `S1` and R4;
     `simp` reads the vector entries (R5) by itself:                                    R6, R4, R5
       Checkpoint: `hb` and `hs` are then `hb : 1 = q 0 + q 1 + q 2` and
         `hs : 100 = q 0 * 120 + q 1 * 100 + q 2 * 80`.
       Checkpoint: without R4 they stop at `hb : 1 = ∑ x, q x` and
         `hs : 100 = ∑ x, q x * ![120, 100, 80] x`.
  3. The witness is `t := q 0`; give it with its positivity, leaving two goals:         R7
     `t < 1/2`: R8 (it needs the instance `hpos 1`).
     Checkpoint: the other goal is then `q = ![q 0, 1 - 2 * q 0, q 0]`.
  4. Two functions are equal when they agree at every `i`; split `i` into 0, 1, 2:      R9, R10
     Checkpoint: after R9 the goal is `q i = ![q 0, 1 - 2 * q 0, q 0] i`.
     `all_goals simp` reads the vector entries (R5) and closes `i = 0`:                R5
     Checkpoint: the goals are then `q 1 = 1 - 2 * q 0` and `q 2 = q 0`.
     Finish both with `all_goals` and R8.
  5. (←) Unpack the `∃` and substitute `q` everywhere:                                   R11
     Checkpoint: the goal is then `IsStatePrice trinomial ![t, 1 - 2 * t, t]`.
  6. Split `IsStatePrice` into its two parts, each with its own variable:              R12
     positivity: R10, then `simp` and R8 in each goal (`<;>` chains them);
     pricing: R10, then `all_goals simp [trinomial, S1, Fin.sum_univ_three]`, R6 with no
     `at` (it works on the goal):                                                R10, R6, R4
     Checkpoint: the goals are then `1 = t + (1 - 2 * t) + t` and
       `100 = t * 120 + (1 - 2 * t) * 100 + t * 80`.
     Finish both with `all_goals ring`.
-/
-- BEGIN SPEC
theorem trinomial_state_prices (q : Fin 3 → ℝ) :
    IsStatePrice trinomial q ↔ ∃ t, 0 < t ∧ t < 1 / 2 ∧ q = ![t, 1 - 2 * t, t] :=
-- END SPEC
  by
    constructor
    · rintro ⟨hpos, hprice⟩
      have hb := hprice 0
      have hs := hprice 1
      simp [trinomial, S1, Fin.sum_univ_three] at hb hs
      refine ⟨q 0, hpos 0, ?_, ?_⟩
      -- WHY: `linarith` never instantiates `hpos`; `q 1 > 0` is what bounds `t` by 1/2.
      · linarith [hpos 1]
      · funext i
        fin_cases i
        all_goals simp
        all_goals linarith
    · rintro ⟨t, ht0, ht1, rfl⟩
      refine ⟨fun ω => ?_, fun i => ?_⟩
      · fin_cases ω <;> simp <;> linarith
      · fin_cases i
        all_goals simp [trinomial, S1, Fin.sum_univ_three]
        all_goals ring

/- SKELETON · call_price_interval   (replace `sorry` with `by`, then these steps)
  1. The call's price under `![t, 1 - 2 * t, t]`, as a `have`:
       hcall : ∀ t : ℝ, ∑ ω, ![t, 1 - 2 * t, t] ω * callPayoff 100 (S1 ω) = 20 * t
     proof: `intro t`; `simp` with R4, `callPayoff`, `S1`; R13; `ring`:              R4, R13
       Checkpoint: after `simp` the goal is
         `t * max (120 - 100) 0 + t * max (80 - 100) 0 = 20 * t`.
       Checkpoint: without `callPayoff` in the `simp` it stops at
         `t * callPayoff 100 120 + (1 - 2 * t) * callPayoff 100 100 + t * callPayoff 100 80 = 20 * t`.
  2. Two sets are equal when they have the same members; then read both memberships:
                                                                              R14, R15, R16
     Checkpoint: the goal is then
       `(∃ q, IsStatePrice trinomial q ∧ c = ∑ ω, q ω * callPayoff 100 (S1 ω)) ↔ 0 < c ∧ c < 10`.
  3. Split the `↔`:                                                                     R1
  4. (→) Unpack, substituting `c` (R11); rewrite `hq` with `trinomial_state_prices`; unpack the
     new `hq`, substituting `q`:                                                R11, R17, R18
     Then `rw [hcall]`, and split the `∧`, finishing both with R8:                R19, R1, R8
       Checkpoint: after `rw [hcall]` the goal is `0 < 20 * t ∧ 20 * t < 10`.
  5. (←) Unpack `0 < c ∧ c < 10`. The witness is `![c / 20, 1 - 2 * (c / 20), c / 20]`,
     given with both parts left open, `refine ⟨w, ?_, ?_⟩` (R7's second form):        R2, R7
     first goal: `rw [trinomial_state_prices]`, then give `t := c / 20` with its proofs:  R17, R20
     second goal: `rw [hcall]`, then `ring`:                                              R19
       Checkpoint: after `rw [hcall]` the goal is `c = 20 * (c / 20)`.
-/
-- BEGIN SPEC
theorem call_price_interval :
    {c : ℝ | ∃ q, IsStatePrice trinomial q ∧ c = ∑ ω, q ω * callPayoff 100 (S1 ω)} =
      Set.Ioo 0 10 :=
-- END SPEC
  by
    have hcall : ∀ t : ℝ, ∑ ω, ![t, 1 - 2 * t, t] ω * callPayoff 100 (S1 ω) = 20 * t := by
      intro t
      simp [Fin.sum_univ_three, callPayoff, S1]
      -- WHY: `simp` leaves `max (120 - 100) 0`; `norm_num` evaluates the numerals.
      norm_num
      ring
    ext c
    rw [Set.mem_setOf_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [trinomial_state_prices] at hq
      obtain ⟨t, ht0, ht1, rfl⟩ := hq
      rw [hcall]
      constructor <;> linarith
    · rintro ⟨h0, h1⟩
      refine ⟨![c / 20, 1 - 2 * (c / 20), c / 20], ?_, ?_⟩
      · rw [trinomial_state_prices]
        exact ⟨c / 20, by linarith, by linarith, rfl⟩
      · rw [hcall]
        ring

end M284

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write out the two pricing equations (bond, stock) as plain linear equations in `q 0, q 1, q 2`.
    Subtracting 100 × the bond's from the stock's gives `q 0 = q 2`; the bond's then gives
    `q 1 = 1 - 2 * q 0`. For (2), the call pays 20 in state 0 only, so it costs `20 * t`.
H2. (1, →) `rintro ⟨hpos, hprice⟩` (R2), `have hb := hprice 0`, `have hs := hprice 1` (R3), and
    `simp [trinomial, S1, Fin.sum_univ_three] at hb hs` (R6, R4). Then
    `refine ⟨q 0, hpos 0, ?_, ?_⟩` (R7), `funext i` (R9), `fin_cases i` (R10).
    (1, ←) `rintro ⟨t, ht0, ht1, rfl⟩` (R11), `refine ⟨fun ω => ?_, fun i => ?_⟩` (R12).
    (2) `ext c` (R14), `rw [Set.mem_setOf_eq, Set.mem_Ioo]` (R15, R16), `constructor` (R1).
H3. (1, →) goals: `linarith [hpos 1]`, then after R9, R10 `all_goals simp`, `all_goals linarith`.
    (1, ←) goals: `fin_cases ω <;> simp <;> linarith`, and
    `fin_cases i`, `all_goals simp [trinomial, S1, Fin.sum_univ_three]`, `all_goals ring`.
    (2, →) `rintro ⟨q, hq, rfl⟩`, `rw [trinomial_state_prices] at hq` (R17),
    `obtain ⟨t, ht0, ht1, rfl⟩ := hq` (R18), `rw [hcall]`, `constructor <;> linarith`.
    (2, ←) `refine ⟨![c / 20, 1 - 2 * (c / 20), c / 20], ?_, ?_⟩`, then
    `rw [trinomial_state_prices]; exact ⟨c / 20, by linarith, by linarith, rfl⟩` (R20)
    and `rw [hcall]; ring`.
-/
