/- M282 | Replicating a claim in the binomial model | 15-20 min | binomial model, replication, delta hedge, complete market, risk-neutral price, law of one price, ExistsUnique, ![..] vectors, cases on Bool, funext, fin_cases, field_simp, linear_combination, Fin.sum_univ_three, le_antisymm, mathlib
GOAL
  One-step binomial market (the MODEL below): a bond costs 1 and pays `1 + r`; a stock costs `S0`
  and pays `u * S0` in the up state `true`, `d * S0` in the down state `false` (`0 < S0`, `-1 < r`,
  `d < u`). A claim pays `V b` in state `b`. Prove: (1) exactly one portfolio `θ : Fin 2 → ℝ` of
  bond and stock replicates the claim (pays `V b` in both states); (2) every replicating portfolio
  costs `(q * V true + (1 - q) * V false) / (1 + r)`, where `q = (1 + r - d) / (u - d)`; (3) if the
  claim also trades, at price `c`, and that 3-asset market has no arbitrage, then `c` is this price.
  Two sittings are possible: finish (1), the hedge, first; then (2) and (3), its price and why no other price
  can hold.

GUIDE
  Entries R1–R19: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M282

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
  The binomial market of this problem:
  · Two states, `true` (up) and `false` (down). Asset 0 is the bond: it costs 1 and pays `1 + r`
    in both states (`r` is the interest rate per period, `-1 < r`). Asset 1 is the stock: it costs
    `S0 > 0` and pays `u * S0` up and `d * S0` down (`u`, `d` are the up and down factors, `d < u`).
    Nothing assumes `d < 1 + r < u`: replication works without it.
  · A claim (a derivative) is a payoff `V : Bool → ℝ`. A portfolio replicates it if it pays
    exactly `V b` in each state `b`.
  · `binomClaim S0 u d r c V` adds the claim to the market as asset 2, at price `c`.
  · `q r u d = (1 + r - d) / (u - d)` is the risk-neutral weight of the up state (E155). It is a
    probability (strictly between 0 and 1) only when `d < 1 + r < u`, which is not assumed here.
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

/-- The risk-neutral weight of the up state in one binomial step: a probability (strictly
between 0 and 1) when `d < 1 + r < u`. -/
noncomputable def q (r u d : ℝ) : ℝ := (1 + r - d) / (u - d)

/-- The one-step binomial market over the states `true` (up) and `false` (down): asset 0 is the
bond (price 1, pays `1 + r`), asset 1 the stock (price `S0`, pays `u * S0` up, `d * S0` down). -/
def binom (S0 u d r : ℝ) : Market Bool 2 where
  price := ![1, S0]
  payoff := ![fun _ => 1 + r, fun b => if b then u * S0 else d * S0]

/-- The binomial market with the claim `V` added as asset 2, trading at price `c`. -/
def binomClaim (S0 u d r c : ℝ) (V : Bool → ℝ) : Market Bool 3 where
  price := ![1, S0, c]
  payoff := ![fun _ => 1 + r, fun b => if b then u * S0 else d * S0, V]
-- END SPEC

/- SKELETON · replication_exists_unique   (replace `sorry` with `by`, then these steps)
  1. What any portfolio pays in each state, as two `have`s:
       hup   : ∀ θ : Fin 2 → ℝ, value (binom S0 u d r) θ true = θ 0 * (1 + r) + θ 1 * (u * S0)
       hdown : ∀ θ : Fin 2 → ℝ, value (binom S0 u d r) θ false = θ 0 * (1 + r) + θ 1 * (d * S0)
     proof of each: `intro θ`, then `simp` with the names `value` and `binom` (R3); `simp`
     applies R1 and R2 by itself:                                                     R1, R2, R3
       Checkpoint: without `binom`, `simp` stops at
         `θ 0 * (binom S0 u d r).payoff 0 false + θ 1 * (binom S0 u d r).payoff 1 false = θ 0 * (1 + r) + θ 1 * (d * S0)`.
  2. The denominators are nonzero (`field_simp` needs these facts in the context; it reads
     `S0 ≠ 0` off `hS0 : 0 < S0` by itself):                                         R5, R6, R7
       hud : u - d ≠ 0,   hr1 : 1 + r ≠ 0
  3. Name the replicating portfolio and split `∃!`. Its stock holding is the delta hedge
     Δ = (V true - V false) / ((u - d) * S0); the bond holding pays for the rest:        R8
       ![(u * V false - d * V true) / ((u - d) * (1 + r)), (V true - V false) / ((u - d) * S0)]
     Checkpoint: the second goal is then
       `∀ (y : Fin 2 → ℝ), (fun θ => ∀ (b : Bool), value (binom S0 u d r) θ b = V b) y → y = ![(u * V false - d * V true) / ((u - d) * (1 + r)), (V true - V false) / ((u - d) * S0)]`
     (`intro` removes the `fun … y`, R8).
  4. It replicates: `intro b` and split the two states (the `false` goal comes first):  R4
     in each goal `rw [hdown]` (`rw [hup]` in the `true` goal), `simp` to read off the
     two entries (R2), clear the denominators, `ring`:                                  R2, R10, ring
       Checkpoint: in the `false` goal, after R10 the goal is
         `u * V false - d * V true + d * (V true - V false) = V false * (u - d)`.
  5. It is the only one: `intro θ hθ`; put `ht : …` := `hθ true` and `hf : …` := `hθ false` in
     the context, `rw [hup] at ht` and `rw [hdown] at hf`; then compare the two entries:  R9
       Checkpoint: before R9 the context has
         `ht : θ 0 * (1 + r) + θ 1 * (u * S0) = V true`, `hf : θ 0 * (1 + r) + θ 1 * (d * S0) = V false`.
     in each goal `simp`, then R10, then R11:                                            R10, R11
       Checkpoint: in the first goal, after R10 the goal is `θ 0 * (u - d) * (1 + r) = u * V false - d * V true`:
         `u` times `hf` minus `d` times `ht` gives it (`θ 1` cancels).
       Checkpoint: in the second, after R10 the goal is `θ 1 * (u - d) * S0 = V true - V false`:
         `ht` minus `hf` gives it (`θ 0` cancels).
-/
-- BEGIN SPEC
theorem replication_exists_unique (S0 u d r : ℝ) (hS0 : 0 < S0) (hr : -1 < r) (hdu : d < u)
    (V : Bool → ℝ) : ∃! θ : Fin 2 → ℝ, ∀ b, value (binom S0 u d r) θ b = V b :=
-- END SPEC
  by
    have hup : ∀ θ : Fin 2 → ℝ,
        value (binom S0 u d r) θ true = θ 0 * (1 + r) + θ 1 * (u * S0) := by
      intro θ
      simp [value, binom]
    have hdown : ∀ θ : Fin 2 → ℝ,
        value (binom S0 u d r) θ false = θ 0 * (1 + r) + θ 1 * (d * S0) := by
      intro θ
      simp [value, binom]
    -- WHY: `field_simp` clears a denominator only when a hypothesis says it is nonzero.
    have hud : u - d ≠ 0 := sub_ne_zero.2 hdu.ne'
    have hr1 : 1 + r ≠ 0 := by linarith
    refine ⟨![(u * V false - d * V true) / ((u - d) * (1 + r)), (V true - V false) / ((u - d) * S0)],
      ?_, ?_⟩
    · intro b
      cases b
      · rw [hdown]; simp; field_simp; ring
      · rw [hup]; simp; field_simp; ring
    · intro θ hθ
      have ht := hθ true
      have hf := hθ false
      rw [hup] at ht
      rw [hdown] at hf
      funext i
      fin_cases i
      · simp
        field_simp
        -- WHY: `u * hf - d * ht` cancels `θ 1`, leaving an equation in `θ 0` alone.
        linear_combination u * hf - d * ht
      · simp
        field_simp
        linear_combination ht - hf

/- SKELETON · replication_cost   (replace `sorry` with `by`, then these steps)
  1. hud : u - d ≠ 0 and hr1 : 1 + r ≠ 0, as in Part 1 (`field_simp` needs both):        R5, R6, R7
  2. Write the claim's payoffs as what `θ` pays, reading `hθ` right to left:
       rw [← hθ true, ← hθ false]
     Checkpoint: the goal is then
       `cost (binom S0 u d r) θ = (q r u d * value (binom S0 u d r) θ true + (1 - q r u d) * value (binom S0 u d r) θ false) / (1 + r)`.
  3. `simp` with the names `cost`, `value`, `binom` and `q`:                               R1, R2, R3
     Checkpoint: the goal is then
       `θ 0 + θ 1 * S0 = ((1 + r - d) / (u - d) * (θ 0 * (1 + r) + θ 1 * (u * S0)) + (1 - (1 + r - d) / (u - d)) * (θ 0 * (1 + r) + θ 1 * (d * S0))) / (1 + r)`.
  4. Clear the denominators, then `ring`:                                                  R10, ring
-/
-- BEGIN SPEC
theorem replication_cost (S0 u d r : ℝ) (hr : -1 < r) (hdu : d < u) (V : Bool → ℝ)
    (θ : Fin 2 → ℝ) (hθ : ∀ b, value (binom S0 u d r) θ b = V b) :
    cost (binom S0 u d r) θ = (q r u d * V true + (1 - q r u d) * V false) / (1 + r) :=
-- END SPEC
  by
    have hud : u - d ≠ 0 := sub_ne_zero.2 hdu.ne'
    have hr1 : 1 + r ≠ 0 := by linarith
    rw [← hθ true, ← hθ false]
    simp [cost, value, binom, q]
    field_simp
    ring

/- SKELETON · law_of_one_price   (replace `sorry` with `by`, then these steps)
  1. Take a replicating portfolio from `replication_exists_unique`, dropping the uniqueness
     part:                                                                                R12
       θ : Fin 2 → ℝ,   hθ : ∀ (b : Bool), value (binom S0 u d r) θ b = V b
  2. Replace the formula by `θ`'s cost: `rw [← replication_cost S0 u d r hr hdu V θ hθ]`.
     Checkpoint: the goal is then `c = cost (binom S0 u d r) θ`.
  3. "Buy the replica, sell the claim" is `![θ 0, θ 1, -1]`; the opposite trade is
     `![-θ 0, -θ 1, 1]`. Their costs and values, as four `have`s:
       hcost  : cost (binomClaim S0 u d r c V) ![θ 0, θ 1, -1] = cost (binom S0 u d r) θ - c
       hval   : ∀ b, value (binomClaim S0 u d r c V) ![θ 0, θ 1, -1] b = value (binom S0 u d r) θ b - V b
       hcost' : cost (binomClaim S0 u d r c V) ![-θ 0, -θ 1, 1] = c - cost (binom S0 u d r) θ
       hval'  : ∀ b, value (binomClaim S0 u d r c V) ![-θ 0, -θ 1, 1] b = V b - value (binom S0 u d r) θ b
     proof of each cost: `simp` with `cost`, `binomClaim`, `binom` and R13, then `ring`.
     proof of each value: `intro b`, R4, and in each goal `simp` with `value`, `binomClaim`,
     `binom` and R13, then `ring`:                                                        R13, R4
       Checkpoint: without R13, `simp` leaves a sum: in hcost it stops at
         `∑ x, ![θ 0, θ 1, -1] x * ![1, S0, c] x = θ 0 + θ 1 * S0 - c`.
  4. Split `=` into two `≤`:                                                              R14
     Checkpoint: the goals are then `c ≤ cost (binom S0 u d r) θ` and `cost (binom S0 u d r) θ ≤ c`.
  5. Each `≤` is M277's argument. Suppose not, restate `h` with `not_le`, and use `hM` at the
     trade that profits: `![θ 0, θ 1, -1]` in the first goal, `![-θ 0, -θ 1, 1]` in the
     second; split `IsArbitrage` taking the `cost < 0` side:                             R15–R18
     goals: `rw [hcost]`, `rw [hval, hθ b]`, `rw [hcost]` (primed names in the second),
     then finish each:                                                                    R19
-/
-- BEGIN SPEC
theorem law_of_one_price (S0 u d r c : ℝ) (hS0 : 0 < S0) (hr : -1 < r) (hdu : d < u)
    (V : Bool → ℝ) (hM : NoArbitrage (binomClaim S0 u d r c V)) :
    c = (q r u d * V true + (1 - q r u d) * V false) / (1 + r) :=
-- END SPEC
  by
    obtain ⟨θ, hθ, -⟩ := replication_exists_unique S0 u d r hS0 hr hdu V
    rw [← replication_cost S0 u d r hr hdu V θ hθ]
    have hcost : cost (binomClaim S0 u d r c V) ![θ 0, θ 1, -1] = cost (binom S0 u d r) θ - c := by
      simp [cost, binomClaim, binom, Fin.sum_univ_three]
      ring
    have hval : ∀ b, value (binomClaim S0 u d r c V) ![θ 0, θ 1, -1] b
        = value (binom S0 u d r) θ b - V b := by
      intro b
      cases b
      · simp [value, binomClaim, binom, Fin.sum_univ_three]
        ring
      · simp [value, binomClaim, binom, Fin.sum_univ_three]
        ring
    have hcost' : cost (binomClaim S0 u d r c V) ![-θ 0, -θ 1, 1] = c - cost (binom S0 u d r) θ := by
      simp [cost, binomClaim, binom, Fin.sum_univ_three]
      ring
    have hval' : ∀ b, value (binomClaim S0 u d r c V) ![-θ 0, -θ 1, 1] b
        = V b - value (binom S0 u d r) θ b := by
      intro b
      cases b
      · simp [value, binomClaim, binom, Fin.sum_univ_three]
        ring
      · simp [value, binomClaim, binom, Fin.sum_univ_three]
        ring
    apply le_antisymm
    · -- WHY: from `h : cost < c`, selling the claim and buying its replica earns `c - cost > 0`
      -- today and pays `V b - V b = 0` tomorrow.
      by_contra h
      rw [not_le] at h
      apply hM ![θ 0, θ 1, -1]
      refine ⟨?_, fun b => ?_, Or.inl ?_⟩
      · rw [hcost]; linarith
      · rw [hval, hθ b]; linarith
      · rw [hcost]; linarith
    · by_contra h
      rw [not_le] at h
      apply hM ![-θ 0, -θ 1, 1]
      refine ⟨?_, fun b => ?_, Or.inl ?_⟩
      · rw [hcost']; linarith
      · rw [hval', hθ b]; linarith
      · rw [hcost']; linarith

end M282

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Replication is two linear equations in the two holdings `θ 0`, `θ 1`, one per state. Write
    what a portfolio pays in each state first (`hup`, `hdown`); then existence is "plug in and
    simplify", uniqueness is "solve the equations", and the price is a `field_simp`/`ring`
    computation. For (3), a claim priced off its replica gives an arbitrage either way round.
H2. hup/hdown: `intro θ; simp [value, binom]` (R3). Existence: `intro b; cases b` (R4), then
    `rw [hdown]` / `rw [hup]`, `simp`, `field_simp` (R10), `ring`. Uniqueness: `funext i; fin_cases i`
    (R9), `simp`, `field_simp`, `linear_combination …` (R11). (3): `obtain ⟨θ, hθ, -⟩ :=
    replication_exists_unique S0 u d r hS0 hr hdu V` (R12), then `apply le_antisymm` (R14).
H3. Uniqueness: `linear_combination u * hf - d * ht` for `θ 0`, `linear_combination ht - hf` for
    `θ 1`. (2): `rw [← hθ true, ← hθ false]; simp [cost, value, binom, q]; field_simp; ring`.
    (3), first `≤`: `by_contra h; rw [not_le] at h; apply hM ![θ 0, θ 1, -1]`, then
    `refine ⟨?_, fun b => ?_, Or.inl ?_⟩` and in the goals `rw [hcost]; linarith`,
    `rw [hval, hθ b]; linarith`, `rw [hcost]; linarith`. The second `≤` uses `![-θ 0, -θ 1, 1]`.
-/
