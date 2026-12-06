/- M277 | Dominance pricing | 10-15 min | no-arbitrage, one-period market, dominance, Pi.single portfolios, Finset.sum_ite_eq', by_contra, not_le, Or.inl/Or.inr witnesses, linarith, mathlib
GOAL
  In a one-period market `M` with no arbitrage (the MODEL below defines market, portfolio, cost,
  value and arbitrage), let asset `j` pay at least as much as asset `i` in every state `ω`
  (`j` dominates `i`). Prove that `j` costs at least as much today: `M.price i ≤ M.price j`.
  If moreover `j` pays strictly more in some state, prove `M.price i < M.price j`.

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M277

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

/- SKELETON · dominance_price_le   (replace `sorry` with `by`, then these steps)
  The portfolio `Pi.single j 1 - Pi.single i 1` holds one unit of `j` and is short one unit of `i`.
  1. Its cost and its value, as two `have`s:
       hcost : cost M (Pi.single j 1 - Pi.single i 1) = M.price j - M.price i
       hval  : ∀ ω, value M (Pi.single j 1 - Pi.single i 1) ω = M.payoff j ω - M.payoff i ω
     proof of each (hval starts with R8): `simp` with the definition's name (so that it
     unfolds it, R1) and R2, R4; `simp` applies R3, R5–R7 by itself:              R1, R2, R4
       Checkpoint: in hcost without R2, `simp` stops at
         `∑ x, Pi.single j 1 x * M.price x - ∑ x, Pi.single i 1 x * M.price x = M.price j - M.price i`.
       Checkpoint: without R4 it stops at
         `∑ x, ((if x = j then 1 else 0) - if x = i then 1 else 0) * M.price x = M.price j - M.price i`.
  2. Suppose not; restate `h : ¬M.price i ≤ M.price j` as `h : M.price j < M.price i`
     (only for readability: `linarith` reads the `¬` form too):                      R9, R10
  3. The portfolio would be an arbitrage: use `hM` at it:                              R11
     Checkpoint: the goal is then `IsArbitrage M (Pi.single j 1 - Pi.single i 1)`.
  4. Split `IsArbitrage`, taking the `cost < 0` side of the `∨`:                       R12
  5. In each goal `rw [hcost]` or `rw [hval]`, then finish
     (the value goal needs the instance `hdom ω`):                                     R13
-/
-- BEGIN SPEC
theorem dominance_price_le {Ω : Type} {n : ℕ} (M : Market Ω n) (hM : NoArbitrage M) (i j : Fin n)
    (hdom : ∀ ω, M.payoff i ω ≤ M.payoff j ω) : M.price i ≤ M.price j :=
-- END SPEC
  by
    have hcost : cost M (Pi.single j 1 - Pi.single i 1) = M.price j - M.price i := by
      simp [cost, Pi.single_apply, sub_mul]
    have hval : ∀ ω, value M (Pi.single j 1 - Pi.single i 1) ω = M.payoff j ω - M.payoff i ω := by
      intro ω
      simp [value, Pi.single_apply, sub_mul]
    by_contra h
    rw [not_le] at h
    apply hM (Pi.single j 1 - Pi.single i 1)
    refine ⟨?_, fun ω => ?_, Or.inl ?_⟩
    · rw [hcost]; linarith
    · rw [hval]; linarith [hdom ω]
    · rw [hcost]; linarith

/- SKELETON · dominance_price_lt   (replace `sorry` with `by`, then these steps)
  1. The same two facts `hcost` and `hval` (a `have` belongs to one proof only):  R1, R2, R4, R8
  2. Name the state where `j` pays strictly more:                                     R14
       ω₀ : Ω,  hω₀ : M.payoff i ω₀ < M.payoff j ω₀
  3. Suppose not; restate `h` as `h : M.price j ≤ M.price i` (with `not_lt`):          R9, R10
  4. The same portfolio would be an arbitrage: use `hM` at it:                         R11
  5. Split `IsArbitrage`; this time the cost may be 0, so take the right side of the
     `∨`, with witness `ω₀`:                                                          R12, R15
     Checkpoint: the third goal is then `0 < value M (Pi.single j 1 - Pi.single i 1) ω₀`.
  6. In each goal `rw [hcost]` or `rw [hval]`, then finish:                            R13
-/
-- BEGIN SPEC
theorem dominance_price_lt {Ω : Type} {n : ℕ} (M : Market Ω n) (hM : NoArbitrage M) (i j : Fin n)
    (hdom : ∀ ω, M.payoff i ω ≤ M.payoff j ω) (hstrict : ∃ ω, M.payoff i ω < M.payoff j ω) :
    M.price i < M.price j :=
-- END SPEC
  by
    have hcost : cost M (Pi.single j 1 - Pi.single i 1) = M.price j - M.price i := by
      simp [cost, Pi.single_apply, sub_mul]
    have hval : ∀ ω, value M (Pi.single j 1 - Pi.single i 1) ω = M.payoff j ω - M.payoff i ω := by
      intro ω
      simp [value, Pi.single_apply, sub_mul]
    obtain ⟨ω₀, hω₀⟩ := hstrict
    by_contra h
    rw [not_lt] at h
    apply hM (Pi.single j 1 - Pi.single i 1)
    -- WHY: the cost may be exactly 0 here, so the strict part must come from the state ω₀.
    refine ⟨?_, fun ω => ?_, Or.inr ⟨ω₀, ?_⟩⟩
    · rw [hcost]; linarith
    · rw [hval]; linarith [hdom ω]
    · rw [hval]; linarith

end M277

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. If dominance were priced the wrong way round, "buy the dominating asset `j`, sell the
    dominated asset `i`" would be an arbitrage. That portfolio is `Pi.single j 1 - Pi.single i 1`
    (R2). Compute its cost and its value first, then argue by contradiction (R9).
H2. hcost and hval: `simp [cost, Pi.single_apply, sub_mul]` (hval: `intro ω` first, `value`).
    Then `by_contra h`, `rw [not_le] at h`, `apply hM (Pi.single j 1 - Pi.single i 1)` (R9–R11).
    For the strict version, `obtain ⟨ω₀, hω₀⟩ := hstrict` before `by_contra` (R14).
H3. `refine ⟨?_, fun ω => ?_, Or.inl ?_⟩` (R12), then in the goals
    `rw [hcost]; linarith`, `rw [hval]; linarith [hdom ω]`, `rw [hcost]; linarith`.
    Strict version: `rw [not_lt] at h` and `refine ⟨?_, fun ω => ?_, Or.inr ⟨ω₀, ?_⟩⟩`; the last
    goal is `rw [hval]; linarith`.
-/
