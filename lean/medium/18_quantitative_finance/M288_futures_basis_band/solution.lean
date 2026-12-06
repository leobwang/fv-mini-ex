/- M288 | No-arbitrage band for the futures basis with a borrow/lend spread | 20 min | no-arbitrage, futures, cost of carry, borrow/lend spread, if-then-else, if_pos/if_neg, split_ifs, by_contra, rintro, nlinarith, mathlib
GOAL
  The spot asset costs `S > 0` today. A futures contract agreed today at the futures price `F`
  costs nothing to enter and pays `ST - F` per unit at the delivery date, when the spot price is
  `ST ≥ 0` (one payment at delivery: MODEL). Cash lent earns the rate `rl ≥ 0`, cash borrowed
  costs the rate `rb` (simple rates for the whole period; in practice `rl ≤ rb`, but the theorem
  does not need it). A portfolio holds `x` units of spot and `y` futures and finances the spot
  with cash (MODEL below). Prove that no such portfolio is an arbitrage iff
  `S * (1 + rl) ≤ F ≤ S * (1 + rb)`: the futures price lies in the cost-of-carry band. (When
  `rl > rb` that band is empty, so the theorem says some portfolio is an arbitrage.)

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M288

/- MODEL: spot, futures and cash over one period, with a borrow/lend spread.
  · This problem leaves the frozen frictionless block of topic 18 (`Market`, `cost`, `value`,
    see M277): borrowing costs more than lending, so a portfolio's payoff is not linear in its
    holdings and the linear `value` cannot express it. In that block an arbitrage may also have a
    negative cost; here every portfolio is financed in full by cash, so it costs exactly 0.
  · Today: one unit of spot costs `S`; a futures position costs nothing. Holdings `x` (spot) and
    `y` (futures) are real numbers of any sign: negative `x` is a short sale, negative `y` a short
    futures position. No transaction costs other than the rate spread, no position limits.
  · The futures position pays `ST - F` per unit once, at delivery. A real futures contract is
    settled every day (marked to market); we ignore that, so `F` is strictly a forward price.
    With deterministic rates and no spread the futures and forward prices coincide.
  · The portfolio costs 0 today: buying `x` units of spot is paid from cash, so the cash account
    starts at `c = -x * S`. Positive `c` is lent and grows to `c * (1 + rl)`; negative `c` is
    borrowed and grows to `c * (1 + rb)` (a debt of `-c * (1 + rb)`). That is `grow rl rb c`.
  · At delivery the spot price is `ST ≥ 0` (any such value can occur). The portfolio then pays
    `x * ST` (the spot), `y * (ST - F)` (the futures) and `grow rl rb (-x * S)` (the cash).
  · An arbitrage never pays a negative amount at any `ST ≥ 0`, and pays a positive amount at
    some `ST ≥ 0`. It cost nothing today, so that is free money.
  · All quantities are in ℝ, never Float.
-/

-- BEGIN SPEC
/-- What the cash amount `c` grows to at delivery: lent (`c ≥ 0`) at the rate `rl`, borrowed
(`c < 0`) at the rate `rb`. -/
noncomputable def grow (rl rb c : ℝ) : ℝ :=
  if 0 ≤ c then c * (1 + rl) else c * (1 + rb)

/-- What the zero-cost portfolio with `x` units of spot and `y` futures pays at delivery when
the spot price is then `ST`. Spot costs `S` today; the futures price is `F`. -/
noncomputable def payoff (S F rl rb x y ST : ℝ) : ℝ :=
  x * ST + y * (ST - F) + grow rl rb (-x * S)

/-- The portfolio `(x, y)` is an arbitrage: it never pays a negative amount and pays a positive
amount at some terminal spot price. -/
def IsArb (S F rl rb x y : ℝ) : Prop :=
  (∀ ST, 0 ≤ ST → 0 ≤ payoff S F rl rb x y ST) ∧ ∃ ST, 0 ≤ ST ∧ 0 < payoff S F rl rb x y ST
-- END SPEC

/- SKELETON · futures_basis_band   (replace `sorry` with `by`, then these steps)
  1. Split the `↔` into its two directions (goals `mp` and `mpr`):                          R1
  (→) No arbitrage gives both bounds.
  2. Assume `hno : ¬∃ x y, IsArb S F rl rb x y`, then split the `∧`:              R2, constructor
  3. Lower bound `S * (1 + rl) ≤ F`. The reverse cash-and-carry `x = -1, y = 1` (sell one unit
     of spot, lend the `S` received, buy one future) pays the same at every `ST`:
       hval : ∀ ST, payoff S F rl rb (-1) 1 ST = S * (1 + rl) - F
     proof: `intro ST`, unfold `payoff` and `grow`, take the `then` branch (its side
     goal `0 ≤ - -1 * S` by R10), then `ring`:                                         R2, R3, R4
     Checkpoint: before `ring` the goal is
       `-1 * ST + 1 * (ST - F) + - -1 * S * (1 + rl) = S * (1 + rl) - F`.
  4. Suppose not; restate `h` as `h : F < S * (1 + rl)`:                                 R6, R7
  5. Then `(-1, 1)` would be an arbitrage: use `hno`, then give the portfolio and split `IsArb`,
     with `0` as the terminal price where it gains:                                       R8, R9
     Checkpoint: after `apply hno` the goal is `∃ x y, IsArb S F rl rb x y`.
     Checkpoint: after `refine` the goals are `0 ≤ payoff S F rl rb (-1) 1 ST` and
       `0 < payoff S F rl rb (-1) 1 0`.
     goals: `rw [hval]`, `rw [hval]`; then finish each:                                       R10
  6. Upper bound `F ≤ S * (1 + rb)`: steps 3–5 again with the cash-and-carry `x = 1, y = -1`
     (borrow `S`, buy one unit of spot, sell one future). The cash `-1 * S` is negative, so
     take the `else` branch (side goal `¬0 ≤ -1 * S` by R10):                         R3–R10
       hval : ∀ ST, payoff S F rl rb 1 (-1) ST = F - S * (1 + rb)
  (←) The band rules out every arbitrage.
  7. Name the two bounds, a portfolio `x y`, and the parts of `IsArb`:                       R11
     Checkpoint: the goal is then `False`, with
       hall : ∀ (ST : ℝ), 0 ≤ ST → 0 ≤ payoff S F rl rb x y ST
       hST₀ : 0 ≤ ST₀
       hpos : 0 < payoff S F rl rb x y ST₀
  8. The futures price is positive, `hF : 0 < F` (it needs the product of `hS` and `hl`): R13
  9. The whole portfolio pays no more than `x + y` futures would:
       key : ∀ ST, payoff S F rl rb x y ST ≤ (x + y) * (ST - F)
     proof: `intro ST`, unfold `payoff` and `grow`, split the `if`, then R13 in each case
     (the case hypothesis gives the sign of `x`, a bound of the band the other factor): R2, R3, R12, R13
     Checkpoint: in the first case (`h : 0 ≤ -x * S`) the goal is
       `x * ST + y * (ST - F) + -x * S * (1 + rl) ≤ (x + y) * (ST - F)`; `linarith` fails there.
 10. Test the portfolio at `ST = 0` and at `ST = 2 * F` (which is `≥ 0` by hF), passing the
     instances of `hall` and `key` there to R13:                                              R14
       hle : x + y ≤ 0          hge : 0 ≤ x + y
 11. So `hsum : x + y = 0` (R10). Take `have k₀ := key ST₀` and `rw [hsum] at k₀`:          R14
     Checkpoint: then `k₀ : payoff S F rl rb x y ST₀ ≤ 0 * (ST₀ - F)`, and hpos contradicts
     it (R10).
-/
-- BEGIN SPEC
theorem futures_basis_band (S F rl rb : ℝ) (hS : 0 < S) (hl : 0 ≤ rl) :
    (¬ ∃ x y, IsArb S F rl rb x y) ↔ S * (1 + rl) ≤ F ∧ F ≤ S * (1 + rb) :=
-- END SPEC
  by
    constructor
    · intro hno
      constructor
      · have hval : ∀ ST, payoff S F rl rb (-1) 1 ST = S * (1 + rl) - F := by
          intro ST
          -- WHY: the cash `- -1 * S = S` is lent, so `grow` takes its `then` branch.
          rw [payoff, grow, if_pos (by linarith)]
          ring
        by_contra h
        rw [not_le] at h
        apply hno
        refine ⟨-1, 1, fun ST _ => ?_, 0, le_refl 0, ?_⟩
        · rw [hval]; linarith
        · rw [hval]; linarith
      · have hval : ∀ ST, payoff S F rl rb 1 (-1) ST = F - S * (1 + rb) := by
          intro ST
          rw [payoff, grow, if_neg (by linarith)]
          ring
        by_contra h
        rw [not_le] at h
        apply hno
        refine ⟨1, -1, fun ST _ => ?_, 0, le_refl 0, ?_⟩
        · rw [hval]; linarith
        · rw [hval]; linarith
    · rintro ⟨hlo, hhi⟩ ⟨x, y, hall, ST₀, hST₀, hpos⟩
      -- WHY: `F > 0` is not a hypothesis; it follows from the lower bound, `S > 0`, `rl ≥ 0`.
      have hF : 0 < F := by nlinarith
      have key : ∀ ST, payoff S F rl rb x y ST ≤ (x + y) * (ST - F) := by
        intro ST
        rw [payoff, grow]
        -- WHY: lent cash (`x ≤ 0`) needs the lower bound, borrowed cash (`x > 0`) the upper one.
        split_ifs with h
        · nlinarith
        · nlinarith
      -- WHY: the bound `(x + y) * (ST - F)` is `-(x + y) * F` at 0 and `(x + y) * F` at `2 * F`.
      have hle : x + y ≤ 0 := by nlinarith [hall 0 (le_refl 0), key 0]
      have hge : 0 ≤ x + y := by nlinarith [hall (2 * F) (by linarith), key (2 * F)]
      have hsum : x + y = 0 := by linarith
      have k₀ := key ST₀
      rw [hsum] at k₀
      linarith

end M288

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (→) If `F < S * (1 + rl)`, selling spot, lending the cash and buying a future locks in
    `S * (1 + rl) - F > 0` whatever `ST` is; if `S * (1 + rb) < F`, borrowing to buy spot and
    selling a future locks in `F - S * (1 + rb) > 0`. (←) If the cash is lent (`x ≤ 0`), the
    lower bound of the band shows the portfolio pays at most `(x + y) * (ST - F)`; if it is
    borrowed (`x > 0`), the upper bound does. Look at that bound at `ST = 0` and at a large `ST`.
H2. (→): `hval` by `rw [payoff, grow, if_pos (by linarith)]` then `ring` (R3, R4; `if_neg` for
    the upper bound, R5), then `by_contra h`, `rw [not_le] at h`, `apply hno` (R6–R8).
    (←): `rintro ⟨hlo, hhi⟩ ⟨x, y, hall, ST₀, hST₀, hpos⟩` (R11); `hF` by `nlinarith`; key by
    `rw [payoff, grow]`, `split_ifs with h` (R12), `nlinarith` (R13).
H3. (→): `refine ⟨-1, 1, fun ST _ => ?_, 0, le_refl 0, ?_⟩` (R9), then `rw [hval]; linarith` in
    both goals. (←): `have hle : x + y ≤ 0 := by nlinarith [hall 0 (le_refl 0), key 0]`, and
    `hge` the same with `hall (2 * F) (by linarith)` and `key (2 * F)` (R14); finally
    `have hsum : x + y = 0 := by linarith`, `have k₀ := key ST₀`, `rw [hsum] at k₀`, `linarith`.
-/
