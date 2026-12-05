/- M356 | Kyle: the insider's best response to linear pricing | 15-20 min | Kyle model, uniform expectation, Fintype.sum_bool, field_simp, le_div_iff₀, eq_div_iff, completing the square, nlinarith, sq_nonneg, iff, le_antisymm, linear_combination, pow_eq_zero_iff, mathlib
GOAL
  Kyle's one-period model. An insider knows the asset's true value `v` and sends a market order of
  `x` units. Noise traders send `u = noise σ ω`, which is `+σ` or `-σ` on a fair coin `ω : Ω = Bool`
  (`sgn ω` is `1` for `true`, `-1` for `false`). The market maker sees only the total flow `x + u` and
  fills it at the linear price `price lam p0 x u = p0 + lam * (x + u)`: `p0` is the prior price and
  `lam > 0` the price impact. The insider earns `profit = x * (v - price)`, and `expProfit` is its
  average `E` over the two coin outcomes. Prove (1) the noise averages out:
  `expProfit = x * ((v - p0) - lam * x)`; (2) `x* = (v - p0) / (2 * lam)` maximises it; (3) `x` is a
  best response (no order earns more) iff `x = x*`.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M356

/- MODEL: one batch auction with an informed trader (Kyle 1985, one period, two-point noise).
  · Everything is a real number (`ℝ`): this is a continuous model, not a tick-level book. No floats.
  · Sign convention: `x > 0` means the insider BUYS `x` units at the clearing price; its cash changes
    by `-x * price` and its position by `+x`. `x < 0` is a sale. The noise order `u` follows the same
    convention.
  · The mark is the true value `v`: the insider's position is worth `x * v` once `v` is revealed, so
    its profit is `x * v - x * price = x * (v - price)`.
  · One period, no time index: both orders arrive together, the market maker sees only the total
    `x + u` and fills all of it at one price. The pricing rule (linear, slope `lam > 0`) is frozen
    here; deriving `lam` from the market maker's break-even condition is the Kyle hard problem.
  · Probability (finite, uniform): `Ω = Bool` is one fair coin and `E f = 1/2 * ∑ ω, f ω` is the
    uniform average over its two outcomes. `v` and `x` are fixed numbers (the insider knows `v` and picks `x`
    before the coin is tossed); only the noise is random.
  · Optimality is explicit: `x` is a best response when `∀ y, expProfit y ≤ expProfit x`. No theorem
    says the insider makes money; (2) and (3) compare orders.
-/

-- BEGIN SPEC
-- The noise traders' coin: `true` = they buy `σ`, `false` = they sell `σ`.
abbrev Ω := Bool

-- `true ↦ 1`, `false ↦ -1`.
noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

-- Uniform average over the two outcomes (`|Ω| = 2`).
noncomputable def E (f : Ω → ℝ) : ℝ := 1 / 2 * ∑ ω, f ω

-- The noise traders' order: `+σ` or `-σ`.
noncomputable def noise (σ : ℝ) (ω : Ω) : ℝ := σ * sgn ω

-- The market maker's linear pricing rule: prior price plus impact times total order flow.
def price (lam p0 x u : ℝ) : ℝ := p0 + lam * (x + u)

-- The insider's profit from the order `x` when the value is `v` and the noise order is `u`.
def profit (lam p0 v x u : ℝ) : ℝ := x * (v - price lam p0 x u)

-- The insider's expected profit: the average over the noise coin.
noncomputable def expProfit (lam p0 σ v x : ℝ) : ℝ :=
  E (fun ω => profit lam p0 v x (noise σ ω))
-- END SPEC

/- SKELETON · expProfit_eq   (replace `sorry` with `by`, then these steps)
  1. One `simp` with the names it must unfold (`expProfit`, `E`, `profit`, `price`, `noise`,
     `sgn`): it expands the sum over the coin and evaluates `sgn` on each outcome:   R1, R2
     Checkpoint: the goal is then `2⁻¹ * (x * (v - (p0 + lam * (x + σ))) + x * (v - (p0 + lam *
     (x + -σ)))) = x * (v - p0 - lam * x)`, with no `∑` and no `if` left.
  2. The `σ` terms cancel; close the polynomial identity:                            ring
-/
-- BEGIN SPEC
theorem expProfit_eq (lam p0 σ v x : ℝ) :
    expProfit lam p0 σ v x = x * ((v - p0) - lam * x) :=
-- END SPEC
  by
    simp [expProfit, E, profit, price, noise, sgn]
    -- WHY: `simp` leaves `2⁻¹ * (… (x + σ) … + … (x + -σ) …)`; the `σ` terms cancel only after
    -- multiplying out, which is `ring`'s job, not `simp`'s.
    ring

/- SKELETON · insider_optimal   (replace `sorry` with `by`, then these steps)
  1. intro x
  2. The best profit in closed form:
       hstar : expProfit lam p0 σ v ((v - p0) / (2 * lam)) = (v - p0) ^ 2 / (4 * lam)
     proof: rw [expProfit_eq], clear the denominators, then ring                     R3
  3. Both sides in closed form, then the division out of the way:                   R4 (R5)
       rw [hstar, expProfit_eq, …]
     Checkpoint: the goal is then `x * (v - p0 - lam * x) * (4 * lam) ≤ (v - p0) ^ 2`, with no
     `expProfit` and no `/` left.
  4. Complete the square: the gap is `(2 * lam * x - (v - p0)) ^ 2`:                 R6
-/
-- BEGIN SPEC
theorem insider_optimal (lam p0 σ v : ℝ) (hlam : 0 < lam) :
    ∀ x, expProfit lam p0 σ v x ≤ expProfit lam p0 σ v ((v - p0) / (2 * lam)) :=
-- END SPEC
  by
    intro x
    have hstar : expProfit lam p0 σ v ((v - p0) / (2 * lam)) = (v - p0) ^ 2 / (4 * lam) := by
      rw [expProfit_eq]
      field_simp
      ring
    rw [hstar, expProfit_eq, le_div_iff₀ (by positivity)]
    -- WHY: bare `nlinarith` fails here; the square `(2λx - a)^2 = 4λ²x² - 4λax + a²` is exactly the
    -- gap `a² - 4λ(ax - λx²)`, and once it is given as a hint the rest is linear.
    nlinarith [sq_nonneg (2 * lam * x - (v - p0))]

/- SKELETON · best_response_iff   (replace `sorry` with `by`, then these steps)
  1. Split the `↔`:                                                                   R7
  2. mp (`h : ∀ y, …` is given):
     a. the same `hstar` as in `insider_optimal` (a `have` belongs to one proof only):   R3
     b. `x` earns exactly the best profit:                                           R8, R9
          heq : expProfit lam p0 σ v x = expProfit lam p0 σ v ((v - p0) / (2 * lam))
        (`insider_optimal` gives `≤`; `h` at `x*` gives `≥`)
     c. closed forms in `heq`, then the division out:                                R10 (R5)
        Checkpoint: `heq : x * (v - p0 - lam * x) * (4 * lam) = (v - p0) ^ 2`.
     d. so the square is zero, and then its base is:                                 R11, R12
          hsq  : (2 * lam * x - (v - p0)) ^ 2 = 0
          hlin : 2 * lam * x - (v - p0) = 0
     e. the goal's division out, then linarith:                                      R10 (R5)
        Checkpoint: the goal is then `x * (2 * lam) = v - p0`.
  3. mpr: substitute `x := x*`; what is left is `insider_optimal`:                    R13, R8
-/
-- BEGIN SPEC
theorem best_response_iff (lam p0 σ v x : ℝ) (hlam : 0 < lam) :
    (∀ y, expProfit lam p0 σ v y ≤ expProfit lam p0 σ v x) ↔ x = (v - p0) / (2 * lam) :=
-- END SPEC
  by
    constructor
    · intro h
      have hstar : expProfit lam p0 σ v ((v - p0) / (2 * lam)) = (v - p0) ^ 2 / (4 * lam) := by
        rw [expProfit_eq]
        field_simp
        ring
      -- WHY: `x` earns at most the top value (`insider_optimal`) and, as a best response, at least
      -- what `x*` earns (`h _`), so exactly the top value.
      have heq : expProfit lam p0 σ v x = expProfit lam p0 σ v ((v - p0) / (2 * lam)) :=
        le_antisymm (insider_optimal lam p0 σ v hlam x) (h _)
      rw [hstar, expProfit_eq, eq_div_iff (by positivity)] at heq
      -- WHY: expanded, `(2λx - a)^2 - 0` is `-(4λx(a - λx) - a^2)`, i.e. `-1` times `heq`'s
      -- left side minus its right side; `linear_combination -heq` checks exactly that with `ring`.
      have hsq : (2 * lam * x - (v - p0)) ^ 2 = 0 := by linear_combination -heq
      have hlin : 2 * lam * x - (v - p0) = 0 := (pow_eq_zero_iff two_ne_zero).mp hsq
      rw [eq_div_iff (by positivity)]
      linarith
    · rintro rfl
      exact insider_optimal lam p0 σ v hlam

end M356

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1): the two coin outcomes add `+lam * σ` and `-lam * σ` to the price, so the average price is
    `p0 + lam * x` and `σ` drops out. (2): by (1) the expected profit is the downward parabola
    `a * x - lam * x ^ 2` with `a = v - p0`; its top is at `a / (2 * lam)`, with value
    `a ^ 2 / (4 * lam)`, and `a ^ 2 - 4 * lam * (a * x - lam * x ^ 2) = (2 * lam * x - a) ^ 2 ≥ 0`.
    (3): a best response earns the top value exactly, so that square is `0`.
H2. (1): `simp [expProfit, E, profit, price, noise, sgn]` then `ring`. (2): `field_simp` (R3) for
    `hstar`; `le_div_iff₀` (R4) with `(by positivity)` (R5); `nlinarith [sq_nonneg …]` (R6).
    (3): `constructor` (R7); `le_antisymm` (R9) of `insider_optimal … x` and `h _` (R8);
    `eq_div_iff` (R10); `linear_combination` (R11); `pow_eq_zero_iff` (R12); `rintro rfl` (R13).
H3. (2): `rw [hstar, expProfit_eq, le_div_iff₀ (by positivity)]`, then
    `nlinarith [sq_nonneg (2 * lam * x - (v - p0))]`.
    (3) mp: `have heq : … := le_antisymm (insider_optimal lam p0 σ v hlam x) (h _)`,
    `rw [hstar, expProfit_eq, eq_div_iff (by positivity)] at heq`,
    `have hsq : (2 * lam * x - (v - p0)) ^ 2 = 0 := by linear_combination -heq`,
    `have hlin := (pow_eq_zero_iff two_ne_zero).mp hsq`, `rw [eq_div_iff (by positivity)]`, `linarith`.
    mpr: `rintro rfl; exact insider_optimal lam p0 σ v hlam`.
-/
