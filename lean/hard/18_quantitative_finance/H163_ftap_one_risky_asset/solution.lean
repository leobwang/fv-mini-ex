/- H163 | Fundamental theorem for one risky asset over n states | 1-1.5 h | fundamental theorem of asset pricing, no-arbitrage, risk-neutral probability, one-period market, explicit arbitrage portfolios, Finset sums, Finset.mul_sum, Finset.sum_pos', by_cases, push Not, Fintype.card casts, if-then-else weights, split_ifs, field_simp, linear_combination, div_lt_one, mathlib
GOAL
  A bond (price 1 today, pays `1 + r` tomorrow, `-1 < r`) and one stock (price `S0` today, pays
  `S ω` tomorrow in state `ω`) trade over a finite, nonempty set `Ω` of states (the MODEL below
  defines market, portfolio, cost, value and arbitrage). Prove that this market has no arbitrage
  iff it has a risk-neutral probability: weights `q ω` with every `q ω > 0`, `∑ ω, q ω = 1` and
  `∑ ω, q ω * S ω = (1 + r) * S0` (the stock's expected payoff under `q` grows like the bond).

GUIDE
  Entries R1–R39: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H163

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
  · Here `Ω` is finite (`[Fintype Ω]`, so sums `∑ ω, …` over all states make sense) and nonempty
    (`[Nonempty Ω]`). Its `Fintype.card Ω` elements are the n states of the title. That count
    is not the `n` of `Market Ω n` above, which counts assets: this market has 2 assets.
  · `stockMarket r S S0` has two assets, bond first. Asset 0, the bond, costs 1 and pays `1 + r`
    in every state (`r` is the riskless rate per period, `-1 < r`). Asset 1, the stock, costs
    `S0` and pays `S ω` in state `ω`. `S0` and `S ω` may have any sign.
  · A probability on the finite `Ω` is a weight vector `q : Ω → ℝ` with `∑ ω, q ω = 1` (no
    σ-algebras). `IsRiskNeutral r S S0 q` asks more: every weight is strictly positive (every
    state stays possible: an "equivalent" probability), and the stock's expected payoff is
    `(1 + r) * S0`, so that `S0 = (∑ ω, q ω * S ω) / (1 + r)`: under `q` the stock earns the
    riskless rate on average.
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
/-- A bond (asset 0: price 1, pays `1 + r` in every state) and one stock (asset 1: price `S0`,
pays `S ω` in state `ω`). -/
def stockMarket {Ω : Type} (r : ℝ) (S : Ω → ℝ) (S0 : ℝ) : Market Ω 2 where
  price := ![1, S0]
  payoff := ![fun _ => 1 + r, S]

/-- `q` is a risk-neutral probability for the stock: every weight is positive, the weights sum
to 1, and the stock's expected payoff under `q` is `(1 + r) * S0`. -/
def IsRiskNeutral {Ω : Type} [Fintype Ω] (r : ℝ) (S : Ω → ℝ) (S0 : ℝ) (q : Ω → ℝ) : Prop :=
  (∀ ω, 0 < q ω) ∧ ∑ ω, q ω = 1 ∧ ∑ ω, q ω * S ω = (1 + r) * S0
-- END SPEC

/- SKELETON · pricing_identity   (milestone 1; replace `sorry` with `by`, then these steps)
  Pricing is linear: the `q`-weighted payoff of any portfolio `θ` is `(1 + r)` times its cost.
  1. Each term of the sum, as a `have` for every state:
       hv : ∀ ω, q ω * value (stockMarket r S S0) θ ω = θ 0 * (1 + r) * q ω + θ 1 * (q ω * S ω)
     proof: `intro ω`, then `simp` with `value`, `stockMarket` and R1 (it does R2 itself), then
     `ring`:                                                                            R1, R2
       Checkpoint: after that `simp` the goal is
         `q ω * (θ 0 * (1 + r) + θ 1 * S ω) = θ 0 * (1 + r) * q ω + θ 1 * (q ω * S ω)`.
  2. The cost, the same way (`simp` alone closes it):
       hc : cost (stockMarket r S S0) θ = θ 0 + θ 1 * S0                                R1, R2
  3. Rewrite every term of the sum with hv (`rw [hv]` cannot: `ω` is bound by the `∑`):     R3
       Checkpoint: the goal is then
         `∑ x, (θ 0 * (1 + r) * q x + θ 1 * (q x * S x)) = (1 + r) * cost (stockMarket r S S0) θ`.
  4. Split the sum, pull the constant factor out of each of the two sums, then
     `rw [hq1, hqS, hc]`:                                                               R4, R5
       Checkpoint: the goal is then
         `θ 0 * (1 + r) * 1 + θ 1 * ((1 + r) * S0) = (1 + r) * (θ 0 + θ 1 * S0)`.
  5. ring
-/
-- MILESTONE (optional: change or delete)
-- Weighting the payoffs by `q` prices every portfolio: `∑ q * value = (1 + r) * cost`.
theorem pricing_identity {Ω : Type} [Fintype Ω] (r : ℝ) (S : Ω → ℝ) (S0 : ℝ) (q : Ω → ℝ)
    (hq1 : ∑ ω, q ω = 1) (hqS : ∑ ω, q ω * S ω = (1 + r) * S0) (θ : Fin 2 → ℝ) :
    ∑ ω, q ω * value (stockMarket r S S0) θ ω = (1 + r) * cost (stockMarket r S S0) θ := by
  have hv : ∀ ω, q ω * value (stockMarket r S S0) θ ω
      = θ 0 * (1 + r) * q ω + θ 1 * (q ω * S ω) := by
    intro ω
    simp [value, stockMarket, Fin.sum_univ_two]
    ring
  have hc : cost (stockMarket r S S0) θ = θ 0 + θ 1 * S0 := by
    simp [cost, stockMarket, Fin.sum_univ_two]
  -- WHY: `ω` is bound inside the `∑`, so `rw [hv]` finds no `ω` to rewrite; `simp only` can.
  simp only [hv]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq1, hqS, hc]
  ring

/- SKELETON · no_arbitrage_of_risk_neutral   (milestone 2, uses milestone 1; replace `sorry` with `by`, then these steps)
  1. Split `hq` into its three parts hpos, h1, hS:                                         R6
  2. Take a portfolio `θ` and the three parts hc, hv, hstrict of `IsArbitrage`:             R7
       Checkpoint: the goal is then `False`.
  3. key : milestone 1 at `θ`
  4. Every term of the weighted sum is `≥ 0`:                                             R10
       hnn : ∀ ω ∈ Finset.univ, 0 ≤ q ω * value (stockMarket r S S0) θ ω
  5. Split hstrict into its two cases:                                                     R11
     cost `< 0`: the weighted sum is `≥ 0` (R8 with hnn); with key, hr and the
       negative cost, `nlinarith` finds the contradiction:                            R8, R12
     some state `ω₀` pays `> 0`: the weighted sum is `> 0` (R9 with hnn and that state,
       R10); with key, hr and `hc`, `nlinarith`:                                 R9, R10, R12
-/
-- MILESTONE (optional: change or delete)
-- The easy direction: a risk-neutral probability rules out arbitrage.
theorem no_arbitrage_of_risk_neutral {Ω : Type} [Fintype Ω] (r : ℝ) (S : Ω → ℝ) (S0 : ℝ)
    (hr : -1 < r) (q : Ω → ℝ) (hq : IsRiskNeutral r S S0 q) :
    NoArbitrage (stockMarket r S S0) := by
  obtain ⟨hpos, h1, hS⟩ := hq
  rintro θ ⟨hc, hv, hstrict⟩
  have key := pricing_identity r S S0 q h1 hS θ
  have hnn : ∀ ω ∈ Finset.univ, 0 ≤ q ω * value (stockMarket r S S0) θ ω :=
    fun ω _ => mul_nonneg (hpos ω).le (hv ω)
  rcases hstrict with hneg | ⟨ω₀, hω₀⟩
  · have hsum := Finset.sum_nonneg hnn
    nlinarith
  · have hsum : 0 < ∑ ω, q ω * value (stockMarket r S S0) θ ω :=
      Finset.sum_pos' hnn ⟨ω₀, Finset.mem_univ _, mul_pos (hpos ω₀) hω₀⟩
    nlinarith

/- SKELETON · straddle_or_flat   (milestone 3; replace `sorry` with `by`, then these steps)
  Write `c` for `(1 + r) * S0`, what `S0` invested in the bond pays tomorrow.
  1. Case on `hlo : ∃ ω, S ω < c`, and inside each case on `hhi : ∃ ω, c < S ω`:          R13
  2. both hold: the left side of the `∨`:                                                 R15
  3. hlo, not hhi: restate `hhi` as `∀ ω, S ω ≤ c`:                                        R14
       Checkpoint: then `hhi : ∀ (ω : Ω), S ω ≤ (1 + r) * S0`.
     name hlo's state and its fact (R6 works on an `∃` too); the goal is the `∨`, not
     `False`, so switch to `False`:                                                 R6, R16
     "short one share, lend `S0`" is an arbitrage: use `hM` at `![S0, -1]`:               R17
     split `IsArbitrage`; its cost is exactly 0, so take the right side of the `∨`
     with hlo's state:                                                                    R18
     goals: cost: `simp` with `cost`, `stockMarket`, R1 closes it;
            every state: `simp` with `value`, `stockMarket`, R1, then R19 with `hhi ω`;
            hlo's state: the same `simp`, then R19.                                  R1, R19
       Checkpoint: after the `simp` in the "every state" goal, the goal is
         `S ω ≤ S0 * (1 + r)`.
  4. not hlo, hhi: the mirror image: restate `hlo`, "borrow `S0`, buy one share"
     `![-S0, 1]`, with hhi's state.                                         R14, R16–R19
  5. neither: restate both; the right side of the `∨`, each `S ω = c` from the two
     inequalities:                                                           R14, R15, R20
-/
-- MILESTONE (optional: change or delete)
-- No arbitrage: the stock pays below `(1 + r) * S0` somewhere and above it somewhere, or always
-- exactly that.
theorem straddle_or_flat {Ω : Type} (r : ℝ) (S : Ω → ℝ) (S0 : ℝ)
    (hM : NoArbitrage (stockMarket r S S0)) :
    ((∃ ω, S ω < (1 + r) * S0) ∧ ∃ ω, (1 + r) * S0 < S ω) ∨ ∀ ω, S ω = (1 + r) * S0 := by
  by_cases hlo : ∃ ω, S ω < (1 + r) * S0
  · by_cases hhi : ∃ ω, (1 + r) * S0 < S ω
    · exact Or.inl ⟨hlo, hhi⟩
    · push Not at hhi
      obtain ⟨ω₁, hω₁⟩ := hlo
      exfalso
      apply hM ![S0, -1]
      refine ⟨?_, fun ω => ?_, Or.inr ⟨ω₁, ?_⟩⟩
      · simp [cost, stockMarket, Fin.sum_univ_two]
      · simp [value, stockMarket, Fin.sum_univ_two]
        linarith [hhi ω]
      · simp [value, stockMarket, Fin.sum_univ_two]
        linarith
  · push Not at hlo
    by_cases hhi : ∃ ω, (1 + r) * S0 < S ω
    · obtain ⟨ω₁, hω₁⟩ := hhi
      exfalso
      apply hM ![-S0, 1]
      refine ⟨?_, fun ω => ?_, Or.inr ⟨ω₁, ?_⟩⟩
      · simp [cost, stockMarket, Fin.sum_univ_two]
      · simp [value, stockMarket, Fin.sum_univ_two]
        linarith [hlo ω]
      · simp [value, stockMarket, Fin.sum_univ_two]
        linarith
    · push Not at hhi
      exact Or.inr fun ω => le_antisymm (hhi ω) (hlo ω)

/- SKELETON · mix_is_risk_neutral   (milestone 4; replace `sorry` with `by`, then these steps)
  `m` is the average stock payoff (`hm`: the payoffs sum to `Fintype.card Ω * m`). The weights put
  `(1 - t) / Fintype.card Ω` on every state (a share `1 - t` of the uniform probability) and the
  extra `t` on `ω₀`. Their stock average is `(1 - t) * m + t * S ω₀`, which `ht` makes `(1 + r) * S0`.
  1. hN : (0 : ℝ) < Fintype.card Ω   (the ℕ fact is R21; R22 moves it to ℝ)           R21, R22
  2. Split `IsRiskNeutral` into its three parts, with `ω` in the first:                    R18
  3. positivity: hu : 0 < (1 - t) / Fintype.card Ω                                         R23
     (state `hu` before splitting: `linarith` treats the division as an unknown, and both
     branches need its sign), then beta-reduce the goal, split the `if`, and finish each
     case with `linarith`:                                                      R24, R25, R19
       Checkpoint: after the beta-reduction the goal is
         `0 < (1 - t) / ↑(Fintype.card Ω) + if ω = ω₀ then t else 0`.
  4. sum 1: `simp` with R4 (it does R27, R28 itself), then clear the denominator, `ring`:
                                                                              R4, R27–R29
       Checkpoint: after that `simp` the goal is
         `↑(Fintype.card Ω) * ((1 - t) / ↑(Fintype.card Ω)) + t = 1`.
       Checkpoint: `field_simp` does not close it: the goal is then `1 - t + t = 1`.
  5. stock average: `simp` with R26, R4, R5 (right to left) and `hm`; then clear the
     denominator, and the goal is a multiple of `ht`:                         R26, R4, R5, R29, R30
       Checkpoint: after that `simp` the goal is
         `(1 - t) / ↑(Fintype.card Ω) * (↑(Fintype.card Ω) * m) + t * S ω₀ = S0 + r * S0`.
       Checkpoint: without R26 that `simp` stops at
         `∑ x, ((1 - t) / ↑(Fintype.card Ω) + if x = ω₀ then t else 0) * S x = (1 + r) * S0`.
       Checkpoint: after `field_simp` the goal is `(1 - t) * m + t * S ω₀ = S0 * (1 + r)`.
-/
-- MILESTONE (optional: change or delete)
-- Mixing the uniform probability with a point mass at `ω₀` gives a risk-neutral probability
-- when the weight `t` of the point mass solves `ht`.
theorem mix_is_risk_neutral {Ω : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] (r : ℝ)
    (S : Ω → ℝ) (S0 m : ℝ) (hm : ∑ ω, S ω = Fintype.card Ω * m) (ω₀ : Ω) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (ht : t * (S ω₀ - m) = (1 + r) * S0 - m) :
    IsRiskNeutral r S S0 (fun ω => (1 - t) / Fintype.card Ω + if ω = ω₀ then t else 0) := by
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  refine ⟨fun ω => ?_, ?_, ?_⟩
  · have hu : 0 < (1 - t) / Fintype.card Ω := div_pos (by linarith) hN
    dsimp only
    split_ifs
    · linarith
    · linarith
  · simp [Finset.sum_add_distrib]
    field_simp
    ring
  · -- WHY: `simp` does not distribute `(a + b) * c` by itself: name `add_mul`.
    simp [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hm]
    field_simp
    linear_combination ht

/- SKELETON · ftap_one_risky_asset   (replace `sorry` with `by`, then these steps)
  Prove the milestones first. Write `c` for `(1 + r) * S0`. The `sorry` sits on its own line
  below `-- END SPEC`: write `by` in its place and indent the steps under it.
  1. Make every `ω = ω₀` decidable, for milestone 4's `if`:                                R31
  2. Split the `↔`: goal `mp` (→) comes first, then `mpr` (←):                             R32
  (→) 3. Assume `hM`. Name the average payoff `m` by its equation (prove it with R29):   R33
           hm : ∑ ω, S ω = ↑(Fintype.card Ω) * m
  4. Milestone 3, split into the straddle case (states ωd below `c`, ωu above `c`)
     and the flat case `hflat : ∀ ω, S ω = c`:                                            R34
  5. straddle, `m ≤ c` (R13): mix with the up state. hpos : 0 < S ωu - m (R19), then
     milestone 4 at `ωu` and `t = (c - m) / (S ωu - m)`, leaving its three hypotheses:     R35
       Checkpoint: the goals are then `0 ≤ ((1 + r) * S0 - m) / (S ωu - m)`,
         `((1 + r) * S0 - m) / (S ωu - m) < 1` and
         `((1 + r) * S0 - m) / (S ωu - m) * (S ωu - m) = (1 + r) * S0 - m`.
     goals: R36 with `hpos.le`;  `rw` with R37 at `hpos`, then R19;  R38 with `hpos.ne'`.
  6. straddle, `c < m` (R14 on the negated case): mix with the down state.
     hneg : S ωd - m < 0, milestone 4 at `ωd`, the same `t` with `S ωd`, and
     goals: R36 (`_of_nonpos`) with `hneg.le`;  `rw` with R37 (`_of_neg`), R19;  R38 with `hneg.ne`.
  7. flat: hc : ∑ ω, S ω = ↑(Fintype.card Ω) * ((1 + r) * S0), by `simp` with `hflat` (R27);
     then milestone 4 with `m = c`, any state (R39) and `t = 0`; its hypotheses by
     `norm_num` (twice) and `ring`.                                                    R27, R39
  (←) 8. Name the probability and its property, then milestone 2.                        R7
-/
-- BEGIN SPEC
theorem ftap_one_risky_asset {Ω : Type} [Fintype Ω] [Nonempty Ω] (r : ℝ) (S : Ω → ℝ) (S0 : ℝ)
    (hr : -1 < r) : NoArbitrage (stockMarket r S S0) ↔ ∃ q, IsRiskNeutral r S S0 q :=
-- END SPEC
  by
    classical
    constructor
    · intro hM
      obtain ⟨m, hm⟩ : ∃ m, ∑ ω, S ω = Fintype.card Ω * m :=
        ⟨(∑ ω, S ω) / Fintype.card Ω, by field_simp⟩
      rcases straddle_or_flat r S S0 hM with ⟨⟨ωd, hd⟩, ⟨ωu, hu⟩⟩ | hflat
      · by_cases hmc : m ≤ (1 + r) * S0
        · have hpos : 0 < S ωu - m := by linarith
          refine ⟨_, mix_is_risk_neutral r S S0 m hm ωu (((1 + r) * S0 - m) / (S ωu - m)) ?_ ?_ ?_⟩
          · exact div_nonneg (by linarith) hpos.le
          · rw [div_lt_one hpos]
            linarith
          · exact div_mul_cancel₀ _ hpos.ne'
        · push Not at hmc
          have hneg : S ωd - m < 0 := by linarith
          refine ⟨_, mix_is_risk_neutral r S S0 m hm ωd (((1 + r) * S0 - m) / (S ωd - m)) ?_ ?_ ?_⟩
          · exact div_nonneg_of_nonpos (by linarith) hneg.le
          · rw [div_lt_one_of_neg hneg]
            linarith
          · exact div_mul_cancel₀ _ hneg.ne
      · have hc : ∑ ω, S ω = Fintype.card Ω * ((1 + r) * S0) := by
          simp [hflat]
        exact ⟨_, mix_is_risk_neutral r S S0 _ hc (Classical.arbitrary Ω) 0 (by norm_num)
          (by norm_num) (by ring)⟩
    · rintro ⟨q, hq⟩
      exact no_arbitrage_of_risk_neutral r S S0 hr q hq

end H163

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (←) is pricing by expectation: weight a portfolio's payoffs by `q` and you get `(1 + r)` times
    its cost (milestone 1), and a positive-weight sum of payoffs `≥ 0` can only be `0`.
    (→) If the stock always pays at least (at most) `(1 + r) * S0`, buying it with borrowed money
    (shorting it to lend) is an arbitrage, unless it always pays exactly that (milestone 3). Then
    mix the uniform probability with a point mass on a state on the far side of `(1 + r) * S0`
    from the uniform average `m` (milestone 4).
H2. Milestone 1: `simp only [hv]` (R3), `Finset.sum_add_distrib`, `← Finset.mul_sum` (R4, R5).
    Milestone 2: `obtain`, `rintro θ ⟨hc, hv, hstrict⟩` (R6, R7), `Finset.sum_nonneg`,
    `Finset.sum_pos'` (R8, R9), `nlinarith` (R12). Milestone 3: `by_cases` twice, `push Not`,
    `obtain ⟨ω₁, hω₁⟩ := hlo`, `exfalso`, `apply hM ![S0, -1]`,
    `refine ⟨?_, fun ω => ?_, Or.inr ⟨ω₁, ?_⟩⟩` (R6, R13–R18).
    Milestone 4: `split_ifs` (R25), `simp [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hm]`,
    `field_simp`, `linear_combination ht` (R26–R30). Main: `classical`, `constructor`, the
    `obtain ⟨m, hm⟩ : ∃ m, … := ⟨_, by field_simp⟩` (R31–R33), then milestone 3 and a case split on
    `m ≤ (1 + r) * S0`.
H3. Up case: `t = ((1 + r) * S0 - m) / (S ωu - m)` with
    `refine ⟨_, mix_is_risk_neutral r S S0 m hm ωu t ?_ ?_ ?_⟩` (R35), then
    `div_nonneg (by linarith) hpos.le`, `rw [div_lt_one hpos]; linarith`,
    `div_mul_cancel₀ _ hpos.ne'` (R36–R38). Down case: the same with `ωd`, `div_nonneg_of_nonpos`,
    `div_lt_one_of_neg hneg`, `hneg.ne`. Flat case: `simp [hflat]` gives `hc`, then
    `mix_is_risk_neutral r S S0 _ hc (Classical.arbitrary Ω) 0 (by norm_num) (by norm_num) (by ring)`.
-/
