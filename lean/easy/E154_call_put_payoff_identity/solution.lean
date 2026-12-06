/- E154 | Call minus put is a forward | 2-3 min | finance, options, payoff, max, unfold, rcases, le_total, max_eq_left, max_eq_right, linarith, le_max_left, le_max_right, mathlib
GOAL
  A European option with strike `K : ℝ` is settled at expiry, when the stock price is `S : ℝ`. The
  call (the right to buy at `K`) pays `callPayoff K S = max (S - K) 0`; the put (the right to sell at
  `K`) pays `putPayoff K S = max (K - S) 0`. Prove that holding a call and selling a put pays
  `S - K`, exactly what a forward contract (buy the stock at `K` for sure) pays, and that the call
  pays at least its intrinsic value `S - K` and never a negative amount.
BANNED: grind, try?

GUIDE
  Entries R1–R7: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E154

-- BEGIN SPEC
-- Payoffs at expiry of European options with strike K on a stock whose price at expiry is S.
-- A call is the right to buy one share at K; a put is the right to sell one share at K.
def callPayoff (K S : ℝ) : ℝ := max (S - K) 0
def putPayoff (K S : ℝ) : ℝ := max (K - S) 0
-- END SPEC

/- SKELETON · call_sub_put
  1. Unfold both payoffs, so the goal shows the two `max`:                   R1
  2. Split on which of `K`, `S` is larger:                                   R2
  3. In each case, remove both `max` (the side condition of each lemma
     follows from `h`), in the order they appear in the goal:                R3, R4 with R5
     case `h : K ≤ S`: first R3, then R4;  case `h : S ≤ K`: first R4, then R3
  4. What is left is algebra:                                                ring
-/
-- BEGIN SPEC
theorem call_sub_put (K S : ℝ) : callPayoff K S - putPayoff K S = S - K :=
-- END SPEC
  by
    unfold callPayoff putPayoff
    rcases le_total K S with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · -- WHY: `rw` rewrites the first `max` in the goal, `max (S - K) 0`; here it is the 0.
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring

/- SKELETON · call_ge_intrinsic
  1. Split the `∧`:                                                          constructor
  2. Each half is one library lemma about `max`. `exact` looks through
     the definition `callPayoff`, so no unfolding is needed:                 R6, R7
-/
-- BEGIN SPEC
theorem call_ge_intrinsic (K S : ℝ) : S - K ≤ callPayoff K S ∧ 0 ≤ callPayoff K S :=
-- END SPEC
  by
    constructor
    · exact le_max_left _ _
    · exact le_max_right _ _

end E154

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A `max` disappears only once you know which argument is larger. Which comparison decides both
    `max (S - K) 0` and `max (K - S) 0` at once?
H2. Unfold, then split with `rcases le_total K S with h | h` (R1, R2). In each case rewrite both
    `max` away with `max_eq_left` / `max_eq_right` (R3, R4); `linarith` proves each side condition
    from `h` (R5). Finish with `ring`.
H3. First case: `rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring`; the second
    case swaps the two lemmas. The second theorem: `constructor`, then `exact le_max_left _ _`
    and `exact le_max_right _ _` (R6, R7).
-/
