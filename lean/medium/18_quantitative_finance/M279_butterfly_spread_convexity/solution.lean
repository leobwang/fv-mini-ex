/- M279 | Call prices are convex in the strike | 15-20 min | no-arbitrage, call options, convexity in the strike, butterfly spread, max_le, le_max_left/right, mul_le_mul_of_nonneg_left, mul_nonneg, Fin.sum_univ_three, ![…] vectors, by_contra, linarith, mathlib
GOAL
  A call with strike `K` pays `callPayoff K s = max (s - K) 0` when the stock ends at `s`. Let `0 ≤ t ≤ 1`.
  (1) `K₂ = t * K₁ + (1 - t) * K₃` gives `callPayoff K₂ s ≤ t * callPayoff K₁ s + (1 - t) * callPayoff K₃ s`.
  (2) No arbitrage among three calls on one stock (call `i`: strike `K i`, price `C i`) and `K 1 = t * K 0 + (1 - t) * K 2` give `C 1 ≤ t * C 0 + (1 - t) * C 2`.

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M279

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
  · A European call with strike `K` pays `callPayoff K s = max (s - K) 0` tomorrow when the stock
    ends at `s`: the right, not the obligation, to buy the stock at `K`.
  · `callMarket S K C` has three assets, all calls on the same stock, whose price tomorrow in state
    `ω` is `S ω`. Call `i` has strike `K i` and costs `C i` today. The strikes need not be ordered.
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

/-- The payoff of a call with strike `K` when the stock ends at price `S`. -/
def callPayoff (K S : ℝ) : ℝ := max (S - K) 0

/-- Three calls on the stock `S`: call `i` has strike `K i` and costs `C i` today. -/
def callMarket {Ω : Type} (S : Ω → ℝ) (K C : Fin 3 → ℝ) : Market Ω 3 where
  price := C
  payoff := fun i ω => callPayoff (K i) (S ω)
-- END SPEC

/- SKELETON · call_payoff_convex   (replace `sorry` with `by`, then these steps)
  1. Unfold `callPayoff`:                                                                R1
     Checkpoint: the goal is then
       `max (s - K₂) 0 ≤ t * max (s - K₁) 0 + (1 - t) * max (s - K₃) 0`.
  2. Four `have`s, the two bounds on each `max` on the right:                       R2, R3
       h1 : s - K₁ ≤ max (s - K₁) 0        h2 : 0 ≤ max (s - K₁) 0
       h3 : s - K₃ ≤ max (s - K₃) 0        h4 : 0 ≤ max (s - K₃) 0
     and the other weight is nonnegative: `ht : 0 ≤ 1 - t` (proof: R7).
  3. A `max` is below a number when both its arguments are:                               R4
     Checkpoint: the goals are then
       `s - K₂ ≤ t * max (s - K₁) 0 + (1 - t) * max (s - K₃) 0` and
       `0 ≤ t * max (s - K₁) 0 + (1 - t) * max (s - K₃) 0`.
  4. First goal: multiply h1 by `t` and h3 by `1 - t` (two `have`s), then finish:      R5, R7
  5. Second goal: the two products `t * max …` and `(1 - t) * max …` are `≥ 0` (two
     `have`s), then finish:                                                           R6, R7
-/
-- BEGIN SPEC
theorem call_payoff_convex (s K₁ K₂ K₃ t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hK : K₂ = t * K₁ + (1 - t) * K₃) :
    callPayoff K₂ s ≤ t * callPayoff K₁ s + (1 - t) * callPayoff K₃ s :=
-- END SPEC
  by
    unfold callPayoff
    have h1 : s - K₁ ≤ max (s - K₁) 0 := le_max_left _ _
    have h2 : 0 ≤ max (s - K₁) 0 := le_max_right _ _
    have h3 : s - K₃ ≤ max (s - K₃) 0 := le_max_left _ _
    have h4 : 0 ≤ max (s - K₃) 0 := le_max_right _ _
    have ht : 0 ≤ 1 - t := by linarith
    apply max_le
    · -- WHY: linarith cannot multiply hypotheses by `t`; it needs the products spelled out.
      have a := mul_le_mul_of_nonneg_left h1 ht0
      have b := mul_le_mul_of_nonneg_left h3 ht
      linarith
    · have a := mul_nonneg ht0 h2
      have b := mul_nonneg ht h4
      linarith

/- SKELETON · call_price_convex   (replace `sorry` with `by`, then these steps)
  The butterfly portfolio `![t, -1, 1 - t]` buys `t` of call 0 and `1 - t` of call 2 and sells
  one call 1.
  1. Its cost and its value, as two `have`s:
       hcost : cost (callMarket S K C) ![t, -1, 1 - t] = t * C 0 - C 1 + (1 - t) * C 2
       hval  : ∀ ω, value (callMarket S K C) ![t, -1, 1 - t] ω =
                 t * callPayoff (K 0) (S ω) - callPayoff (K 1) (S ω) + (1 - t) * callPayoff (K 2) (S ω)
     proof of each (hval starts with R11): one `simp` that unfolds the definitions and
     writes the sum out; it leaves an `a + -b = a - b` identity, which W3 shows how to close:
                                                                                  R8, R9, R10
       Checkpoint: in hcost, after the `simp` the goal is `t * C 0 + -C 1 = t * C 0 - C 1`.
       Checkpoint: without R8 it stops at
         `∑ x, ![t, -1, 1 - t] x * C x = t * C 0 - C 1 + (1 - t) * C 2`.
  2. Suppose not, and restate `h` as `h : t * C 0 + (1 - t) * C 2 < C 1`:            R12, R13
  3. The butterfly would be an arbitrage: use `hM` at it:                                R14
     Checkpoint: the goal is then `IsArbitrage (callMarket S K C) ![t, -1, 1 - t]`.
  4. Split `IsArbitrage`, taking the `cost < 0` side of the `∨`:                         R15
     goals: `rw [hcost]`, `rw [hval]`, `rw [hcost]`.
  5. Finish each goal. The value goal needs part (1) at the state `ω`: apply
     `call_payoff_convex` to the end price `S ω`, the strikes, `t` and its hypotheses:     R16
-/
-- BEGIN SPEC
theorem call_price_convex {Ω : Type} (S : Ω → ℝ) (K C : Fin 3 → ℝ)
    (hM : NoArbitrage (callMarket S K C)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hK : K 1 = t * K 0 + (1 - t) * K 2) :
    C 1 ≤ t * C 0 + (1 - t) * C 2 :=
-- END SPEC
  by
    have hcost : cost (callMarket S K C) ![t, -1, 1 - t] = t * C 0 - C 1 + (1 - t) * C 2 := by
      simp [cost, callMarket, Fin.sum_univ_three]
      ring
    have hval : ∀ ω, value (callMarket S K C) ![t, -1, 1 - t] ω =
        t * callPayoff (K 0) (S ω) - callPayoff (K 1) (S ω) + (1 - t) * callPayoff (K 2) (S ω) := by
      intro ω
      simp [value, callMarket, Fin.sum_univ_three]
      ring
    by_contra h
    rw [not_le] at h
    apply hM ![t, -1, 1 - t]
    refine ⟨?_, fun ω => ?_, Or.inl ?_⟩
    · rw [hcost]; linarith
    · -- WHY: the butterfly never pays a negative amount: that is part (1) at the state ω.
      rw [hval]; linarith [call_payoff_convex (S ω) (K 0) (K 1) (K 2) t ht0 ht1 hK]
    · rw [hcost]; linarith

end M279

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) The right side is at least `t * (s - K₁) + (1 - t) * (s - K₃) = s - K₂` and at least `0`,
    and `max (s - K₂) 0` is the larger of those two. (2) If the middle call were too expensive,
    "sell it, buy `t` of call 0 and `1 - t` of call 2" would be an arbitrage; part (1) says it
    never pays a negative amount.
H2. (1) `unfold callPayoff`, the four bounds from `le_max_left`/`le_max_right` (R2, R3), then
    `apply max_le` (R4). `linarith` cannot multiply by `t`: hand it the products from
    `mul_le_mul_of_nonneg_left` and `mul_nonneg` (R5, R6). (2) hcost and hval:
    `simp [cost, callMarket, Fin.sum_univ_three]` (hval: `intro ω` first, `value`), then `ring`.
    Then `by_contra h`, `rw [not_le] at h`, `apply hM ![t, -1, 1 - t]` (R12–R14).
H3. (1) First goal: `have a := mul_le_mul_of_nonneg_left h1 ht0` and
    `have b := mul_le_mul_of_nonneg_left h3 ht`, then `linarith`. Second goal:
    `have a := mul_nonneg ht0 h2` and `have b := mul_nonneg ht h4`, then `linarith`.
    (2) `refine ⟨?_, fun ω => ?_, Or.inl ?_⟩` (R15), then in the goals `rw [hcost]; linarith`,
    `rw [hval]; linarith [call_payoff_convex (S ω) (K 0) (K 1) (K 2) t ht0 ht1 hK]`,
    `rw [hcost]; linarith`.
-/
