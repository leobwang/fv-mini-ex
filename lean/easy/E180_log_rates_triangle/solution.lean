/- E180 | Triangular arbitrage as a negative log-cycle | 3 min | arbitrage, exchange rates, Real.log, Real.log_mul, Real.log_pos_iff, positivity, linarith, mathlib
GOAL
  Three currencies USD → EUR → JPY → USD with positive exchange rates `a b c : ℝ`, where a rate is
  the number of units of the next currency received for one unit of the current one (`a` EUR per
  USD, `b` JPY per EUR, `c` USD per JPY; no fees). One round trip turns 1 USD into `a * b * c` USD.
  Give each edge the weight `-Real.log rate` (`Real.log` is the natural logarithm). Prove that the
  round trip is profitable, `1 < a * b * c`, exactly when the cycle's total weight is negative.

GUIDE
  Entries R1–R7: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E180

/- SKELETON · arbitrage_iff_negative_log_cycle
  1. Turn `1 < a * b * c` into `0 < Real.log (a * b * c)`;
     its side condition `0 ≤ a * b * c` is closed on the spot:              R1, R2
  2. Split the log of the product: `a * b * c` is `(a * b) * c`, so the
     outer product goes first, then `a * b`; side conditions `≠ 0`:         R3, R4 (or R2)
  3. Split the `↔` into two implications; in each, name the hypothesis
     and finish by linear arithmetic on the three logs:                     R5, R6, R7
-/
-- BEGIN SPEC
-- Rates are positive reals with no fees: `a` EUR per USD, `b` JPY per EUR, `c` USD per JPY.
-- One cycle USD → EUR → JPY → USD turns 1 USD into `a * b * c` USD.
-- The weight of an edge with rate `r` is `-Real.log r`; a cycle's weight is the sum over its edges.
theorem arbitrage_iff_negative_log_cycle (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1 < a * b * c ↔ -Real.log a + -Real.log b + -Real.log c < 0 :=
-- END SPEC
  by
    rw [← Real.log_pos_iff (by positivity), Real.log_mul (by positivity) hc.ne',
      Real.log_mul ha.ne' hb.ne']
    constructor <;> intro h <;> linarith

end E180

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `linarith` can finish once both sides talk about the same three numbers `Real.log a`,
    `Real.log b`, `Real.log c`. So move the left side into logs first (R1), then split the log of
    the product into a sum (R3).
H2. `rw [← Real.log_pos_iff (by positivity)]` turns `1 < a * b * c` into `0 < Real.log (a * b * c)`
    (R1, R2). Then `rw [Real.log_mul _ _, Real.log_mul _ _]`, the outer product `(a * b) * c` first,
    with `≠ 0` proofs from `ha`, `hb`, `hc` (R3, R4).
H3. After the rewrites: `constructor <;> intro h <;> linarith` (R5, R6, R7). The second rewrite is
    `Real.log_mul ha.ne' hb.ne'`; the first needs `a * b ≠ 0`, which `(by positivity)` proves.
-/
