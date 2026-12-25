/- H169 | The fundamental theorem of asset pricing (finite, one period) | 1.5-2 h | fundamental theorem of asset pricing, no-arbitrage, state prices, one-period market, separating hyperplane, geometric_hahn_banach_compact_closed, stdSimplex, LinearMap, LinearMap.range, StrongDual, Option, Fintype.sum_option, Pi.single, map_sum, map_smul, field_simp, mathlib
GOAL
  In a one-period market `M` over a finite set `Ω` of states (the MODEL below defines market,
  portfolio, cost, value, arbitrage and state prices), prove the fundamental theorem of asset
  pricing: `M` has no arbitrage iff it has a state-price vector `ψ` (every `ψ ω > 0`, and every
  asset's price is `∑ ω, ψ ω * M.payoff i ω`). If one asset is a bond that costs 1 today and pays
  `1 + r` in every state (`r` is the riskless interest rate), then `q ω := (1 + r) * ψ ω` is a
  risk-neutral probability (all `q ω > 0` and they add up to 1); this remark is not part of the
  theorem. The hard direction separates the simplex (the vectors `x ≥ 0` with `∑ x = 1`) from the
  subspace of portfolio gains by a hyperplane (Hahn-Banach).

GUIDE
  Entries R1–R42: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H169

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
  This problem adds:
  · No bond is assumed: the theorem holds for any `n` assets, and `Ω` may even be empty.
  · The proof works in `Option Ω → ℝ`: one coordinate `none` for today and one coordinate `some ω`
    for each state tomorrow. A portfolio's gain there is `-cost` today and its payoff tomorrow.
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

/- SKELETON · no_arbitrage_of_state_price   (milestone 1; replace `sorry` with `by`, then these steps)
  The easy direction, as in M280.
  1. Split `hψ` into `hpos : ∀ (ω : Ω), 0 < ψ ω` and `hp` (the pricing equations):          R1
  2. Linear pricing, as a `have` for every portfolio:
       hlin : ∀ θ, cost M θ = ∑ ω, ψ ω * value M θ ω
     proof: `intro θ`, unfold `cost` and `value`, `simp only` with `hp` and R3,
     swap the double sum on the left, then reorder the factors:                      R2–R5
       Checkpoint: after the `simp only` the goal is
         `∑ x, ∑ i, θ x * (ψ i * M.payoff x i) = ∑ x, ∑ i, ψ x * (θ i * M.payoff i x)`.
  3. Take a portfolio `θ` and the three parts `hc`, `hv`, `hs` of `IsArbitrage`:              R6
       Checkpoint: the goal is then `False`.
  4. Every term of the state-price sum is `≥ 0`:                                            R7
       hnn : ∀ ω ∈ Finset.univ, 0 ≤ ψ ω * value M θ ω
  5. Split `hs` into its two cases:                                                         R10
     goals: cost `< 0`: R8 with hnn, then R11 with `hlin θ`;
            a state `ω₀` pays `> 0`: R9 with hnn, ω₀ and R7 for its term, then R11 with `hlin θ`.
       Checkpoint: R8 adds `hsum : 0 ≤ ∑ i, ψ i * value M θ i`.
-/
-- MILESTONE (optional: change or delete)
-- State prices rule out arbitrage.
theorem no_arbitrage_of_state_price {Ω : Type} [Fintype Ω] {n : ℕ} (M : Market Ω n) (ψ : Ω → ℝ)
    (hψ : IsStatePrice M ψ) : NoArbitrage M := by
  obtain ⟨hpos, hp⟩ := hψ
  have hlin : ∀ θ, cost M θ = ∑ ω, ψ ω * value M θ ω := by
    intro θ
    unfold cost value
    -- WHY: `rw [hp]` cannot reach `M.price i` under `∑ i`; `simp only` can.
    simp only [hp, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  rintro θ ⟨hc, hv, hs⟩
  have hnn : ∀ ω ∈ Finset.univ, 0 ≤ ψ ω * value M θ ω := fun ω _ => mul_nonneg (hpos ω).le (hv ω)
  rcases hs with hneg | ⟨ω₀, hω₀⟩
  · have hsum := Finset.sum_nonneg hnn
    linarith [hlin θ]
  · have hsum := Finset.sum_pos' hnn ⟨ω₀, Finset.mem_univ ω₀, mul_pos (hpos ω₀) hω₀⟩
    linarith [hlin θ]

/- SKELETON · gain   (milestone 2; replace each `sorry` with `by`, then these steps)
  `gain M θ` is what the portfolio `θ` gives you, as a vector with one coordinate per date and
  state: `-cost M θ` at `none` (today: you pay the cost) and `value M θ ω` at `some ω`. The
  formula `toFun` is given; the two holes say that it is linear (R12).
  map_add' θ η:
  1. An equation between functions → one coordinate `o`:                                    R13
       Checkpoint: the goal is then
         `o.elim (-cost M (θ + η)) (value M (θ + η)) =
            ((fun o => o.elim (-cost M θ) (value M θ)) + fun o => o.elim (-cost M η) (value M η)) o`.
  2. One goal for `o = none`, one for `o = some val✝`:                                      R14
  3. In both: `simp` with `cost`, `value` and R16 (it does R15 by itself).                R15, R16
       Checkpoint: without R16 the `some` goal stops at
         `∑ x, (θ x + η x) * M.payoff x val✝ = ∑ i, θ i * M.payoff i val✝ + ∑ i, η i * M.payoff i val✝`.
     The `none` goal is then left as
         `-∑ x, η x * M.price x + -∑ x, θ x * M.price x = -∑ x, θ x * M.price x + -∑ x, η x * M.price x`:
     close it with `ring`.
  map_smul' c θ:
  4. Steps 1 and 2 again, then `simp` with `cost`, `value` and R17 closes both goals.  R13–R15, R17
-/
-- MILESTONE (optional: change or delete; disjoint_simplex_gain uses gain)
-- The gain map: today's cash `-cost` at `none`, tomorrow's payoff at `some ω`.
def gain {Ω : Type} {n : ℕ} (M : Market Ω n) : (Fin n → ℝ) →ₗ[ℝ] (Option Ω → ℝ) where
  toFun θ o := o.elim (-cost M θ) (value M θ)
  map_add' θ η := by
    funext o
    cases o
    all_goals simp [cost, value, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c θ := by
    funext o
    cases o
    all_goals simp [cost, value, mul_assoc, Finset.mul_sum]

/- SKELETON · disjoint_simplex_gain   (milestone 3, uses milestone 2; replace `sorry` with `by`, then these steps)
  No gain lies in the simplex: a gain `≥ 0` in every coordinate with coordinates adding up to 1
  would be an arbitrage.
  1. "Disjoint" → "no point of the simplex is a gain":                                      R18
       Checkpoint: the goal is then
         `∀ ⦃a : Option Ω → ℝ⦄, a ∈ stdSimplex ℝ (Option Ω) → a ∉ ↑(gain M).range`.
  2. Take the point, the two parts of its simplex membership, and the portfolio `θ` whose gain
     it is (`rfl` replaces the point by `gain M θ`):                                      R19
       Checkpoint: the goal is then `False`, with `hx0 : ∀ (x : Option Ω), 0 ≤ (gain M) θ x`
         and `hx1 : ∑ x, (gain M) θ x = 1`.
  3. hv : ∀ ω, 0 ≤ value M θ ω, from `hx0 (some ω)` with `simpa` and `gain`:              R20
     hc := hx0 none
  4. Split the sum in `hx1` at `none`, then `simp` with `gain` at `hc` and `hx1`:       R21, R20
       Checkpoint: then `hc : cost M θ ≤ 0` and `hx1 : -cost M θ + ∑ x, value M θ x = 1`.
  5. `θ` would be an arbitrage (R22); give `hc` and `hv` to `refine`, leaving the strict part:
                                                                                         R22
  6. Suppose it fails, and push the negation inward:                                   R23, R24
       Checkpoint: then `h : 0 ≤ cost M θ ∧ ∀ (ω : Ω), value M θ ω ≤ 0`.
  7. hsum : ∑ ω, value M θ ω ≤ 0 from `h.2` (write its type: R25 needs to know the sum);
     then R11 with `h.1`.                                                              R25, R11
-/
-- MILESTONE (optional: change or delete)
-- No arbitrage: the simplex of `Option Ω → ℝ` and the range of the gain map do not meet.
theorem disjoint_simplex_gain {Ω : Type} [Fintype Ω] {n : ℕ} (M : Market Ω n)
    (hM : NoArbitrage M) :
    Disjoint (stdSimplex ℝ (Option Ω)) (LinearMap.range (gain M) : Set (Option Ω → ℝ)) := by
  rw [Set.disjoint_left]
  rintro x ⟨hx0, hx1⟩ ⟨θ, rfl⟩
  have hv : ∀ ω, 0 ≤ value M θ ω := fun ω => by simpa [gain] using hx0 (some ω)
  have hc := hx0 none
  rw [Fintype.sum_option] at hx1
  simp [gain] at hc hx1
  apply hM θ
  refine ⟨hc, hv, ?_⟩
  by_contra h
  push Not at h
  -- WHY: with its type written out, `Finset.sum_nonpos` knows which sum to bound.
  have hsum : ∑ ω, value M θ ω ≤ 0 := Finset.sum_nonpos (fun ω _ => h.2 ω)
  linarith [h.1]

/- SKELETON · eq_zero_of_lt_on_submodule   (milestone 4; replace `sorry` with `by`, then these steps)
  A linear functional bounded below on a subspace is 0 there: otherwise scale `b` until `f`
  takes the value `v - 1` on it.
  1. `intro b hb`, then suppose `f b ≠ 0`:                                                  R23
       Checkpoint: then `hne : ¬f b = 0` and the goal is `False`.
  2. hlt : `h` at the point `((v - 1) / f b) • b`, which is in `L` by R26:                  R26
       Checkpoint: then `hlt : v < f (((v - 1) / f b) • b)`.
  3. `rw ... at hlt` with R27, then R28 with `hne`:                                    R27, R28
       Checkpoint: then `hlt : v < v - 1`.
  4. linarith
-/
-- MILESTONE (optional: change or delete)
-- A continuous linear functional bounded below on a subspace vanishes on it.
theorem eq_zero_of_lt_on_submodule {ι : Type} [Fintype ι] (f : StrongDual ℝ (ι → ℝ))
    (L : Submodule ℝ (ι → ℝ)) (v : ℝ) (h : ∀ b ∈ L, v < f b) : ∀ b ∈ L, f b = 0 := by
  intro b hb
  by_contra hne
  -- WHY: the parentheses matter: `((v - 1) / f b) • b`, a number times the vector `b`.
  have hlt := h (((v - 1) / f b) • b) (L.smul_mem _ hb)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
  linarith

/- SKELETON · apply_eq_sum_single   (milestone 5; replace `sorry` with `by`, then these steps)
  A linear functional on `ι → ℝ` is determined by its values on the unit vectors `Pi.single j 1`.
  1. Rewrite only the first `x` (the one inside `f x`) as a sum of unit vectors:            R29
       Checkpoint: the goal is then `f (∑ i, x i • Pi.single i 1) = ∑ j, x j * f (Pi.single j 1)`.
  2. `f` of a sum → the sum of the `f`s:                                                    R30
       Checkpoint: the goal is then `∑ x_1, f (x x_1 • Pi.single x_1 1) = ∑ j, x j * f (Pi.single j 1)`.
  3. Pull each scalar out of `f`: `simp only` with R27.                                     R27
-/
-- MILESTONE (optional: change or delete)
-- A linear functional in coordinates: `f x = ∑ j, x j * f (unit vector j)`.
theorem apply_eq_sum_single {ι : Type} [Fintype ι] [DecidableEq ι] (f : StrongDual ℝ (ι → ℝ))
    (x : ι → ℝ) : f x = ∑ j, x j * f (Pi.single j 1) := by
  -- WHY: `rw` would rewrite every `x`, the ones in `x j` on the right too.
  nth_rw 1 [pi_eq_sum_univ' x]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

/- SKELETON · ftap_finite_general   (replace `sorry` with `by`, then these steps)
  Prove the milestones first.
  1. Make every equation of states decidable (`Pi.single (some ω) 1` needs it):            R31
  2. Split the `↔` (goals `mp` and `mpr`); do `mp` first:                                   R32
  (→) 3. `intro hM`. Separate the simplex from the range of `gain M`: the simplex is
         convex and compact, the range is a subspace (so convex, and closed in finite
         dimension), and milestone 3 says they are disjoint:                                R33
       Checkpoint: then `f : StrongDual ℝ (Option Ω → ℝ)`, `u v : ℝ`,
         `hfu : ∀ a ∈ stdSimplex ℝ (Option Ω), f a < u`, `huv : u < v` and
         `hfv : ∀ b ∈ ↑(gain M).range, v < f b`, with goal `∃ ψ, IsStatePrice M ψ`.
  4. `0` is a gain, so hv0 : v < 0                                                          R34
  5. Each unit vector lies in the simplex, so `f` is below `u < v < 0` there:          R35, R11
       hneg : ∀ (j : Option Ω), f (Pi.single j 1) < 0
  6. hzero : milestone 4 at `f`, the range of `gain M`, `v` and `hfv`
       Checkpoint: `hzero : ∀ b ∈ (gain M).range, f b = 0`.
  7. The state prices are `fun ω => f (Pi.single (some ω) 1) / f (Pi.single none 1)`.
     Give them and split `IsStatePrice`:                                                    R37
     goals: positivity: R38 with `hneg _` twice;
            the price of asset `i`: steps 8–9.
  8. h : `hzero` at the gain of `Pi.single i 1` (the portfolio "one unit of asset `i`"),
     which is in the range by R36. Then `rw ... at h` with milestone 5 and R21, and `simp`
     at `h` with `gain`, `cost`, `value` and `Pi.single_apply`:                   R36, R21, R20
       Checkpoint: then
         `h : -(M.price i * f (Pi.single none 1)) + ∑ x, M.payoff i x * f (Pi.single (some x) 1) = 0`.
  9. Clear the division in the goal, then match `h`:                         R39, R40, R41, R42
       Checkpoint: after R39 the goal is
         `M.price i = ∑ x, f (Pi.single (some x) 1) * M.payoff i x / f (Pi.single none 1)`.
       Checkpoint: after R40, R41 (with `(hneg none).ne`) and R42 the goal is
         `M.price i * f (Pi.single none 1) = ∑ x, M.payoff i x * f (Pi.single (some x) 1)`;
       R11 with `h` closes it.
  (←) 10. Name the state prices and their property, then milestone 1.                       R6
-/
-- BEGIN SPEC
theorem ftap_finite_general {Ω : Type} [Fintype Ω] {n : ℕ} (M : Market Ω n) :
    NoArbitrage M ↔ ∃ ψ, IsStatePrice M ψ :=
-- END SPEC
  by
    classical
    constructor
    · intro hM
      obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed
        (convex_stdSimplex ℝ _) (isCompact_stdSimplex ℝ _) (LinearMap.range (gain M)).convex
        (LinearMap.range (gain M)).closed_of_finiteDimensional (disjoint_simplex_gain M hM)
      have hv0 : v < 0 := by simpa using hfv 0 (LinearMap.range (gain M)).zero_mem
      have hneg : ∀ j, f (Pi.single j 1) < 0 := fun j => by
        linarith [hfu _ (single_mem_stdSimplex ℝ j)]
      have hzero := eq_zero_of_lt_on_submodule f _ v hfv
      refine ⟨fun ω => f (Pi.single (some ω) 1) / f (Pi.single none 1), fun ω => ?_, fun i => ?_⟩
      · exact div_pos_of_neg_of_neg (hneg _) (hneg _)
      · have h := hzero (gain M (Pi.single i 1)) (LinearMap.mem_range_self _ _)
        rw [apply_eq_sum_single, Fintype.sum_option] at h
        simp [gain, cost, value, Pi.single_apply] at h
        field_simp
        -- WHY: `f (Pi.single none 1) < 0`, so it is `≠ 0` and can be multiplied across.
        rw [← Finset.sum_div, eq_div_iff (hneg none).ne]
        simp only [mul_comm (f _)]
        linarith
    · rintro ⟨ψ, hψ⟩
      exact no_arbitrage_of_state_price M ψ hψ

end H169

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (←) is M280. (→): the gains of all portfolios form a subspace `L` of `Option Ω → ℝ`, and no
    arbitrage means that `L` misses the simplex (milestone 3). Separate the two by a functional
    `f`: below `u` on the simplex, above `v` on `L`. A functional bounded below on a subspace is 0
    on it (milestone 4), and `0 ∈ L` gives `f < 0` on the simplex. Then `f` of the gain of asset
    `i` is 0; written in coordinates (milestone 5), that is the pricing equation, with
    `ψ ω = f (unit vector at some ω) / f (unit vector at none)`.
H2. Milestone 1: R1–R11 as in M280. Milestone 2: `funext o`, `cases o`, `simp [cost, value, …]`
    (R13–R17). Milestone 3: `rw [Set.disjoint_left]`, `rintro x ⟨hx0, hx1⟩ ⟨θ, rfl⟩`,
    `rw [Fintype.sum_option] at hx1`, `apply hM θ`, `by_contra h`, `push Not at h` (R18–R25).
    Milestone 4: `L.smul_mem`, `map_smul`, `smul_eq_mul`, `div_mul_cancel₀` (R26–R28). Milestone 5:
    `nth_rw 1 [pi_eq_sum_univ' x]`, `map_sum` (R29, R30). Main: `classical`, `constructor`, then
    `obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed …` (R31–R33).
H3. The separation (R33): `geometric_hahn_banach_compact_closed (convex_stdSimplex ℝ _)
    (isCompact_stdSimplex ℝ _) (LinearMap.range (gain M)).convex
    (LinearMap.range (gain M)).closed_of_finiteDimensional (disjoint_simplex_gain M hM)`.
    The witness (R37): `refine ⟨fun ω => f (Pi.single (some ω) 1) / f (Pi.single none 1), fun ω => ?_, fun i => ?_⟩`.
    goals: positivity by R38 with `hneg _` twice; the price of asset `i` by SKELETON steps 8–9
    (W3 is the same algebra on the guide's own objects).
-/
