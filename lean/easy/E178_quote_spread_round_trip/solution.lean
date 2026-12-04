/- E178 | Quotes in ticks: the spread is the round-trip cost | 2-3 min | trading, quote, spread, ticks and lots, structure, unfold, ring, mul_pos, exact_mod_cast, mathlib
GOAL
  Prices are integer ticks (`ℤ`) and quantities integer lots (`ℕ`). A quote `q` has a bid `q.bid`
  (the price you can sell at) and an ask `q.ask` (the price you can buy at); its spread is
  `q.ask - q.bid`. A trade of signed quantity `qty` (`qty > 0` buys) at price `px` changes cash by
  `-(qty * px)`. `roundTrip q n` is the cash change from buying `n` lots at the ask and selling them
  back at the bid. Prove it equals `-(n * spread)`, and that it is negative whenever `bid < ask` and
  `n > 0`: crossing the spread and back always costs money.

GUIDE
  Entries R1–R6: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E178

-- BEGIN SPEC
-- Prices are integer ticks (ℤ); unsigned quantities are integer lots (ℕ).
-- A two-sided quote: you sell at the bid and buy at the ask.
structure Quote where
  bid : ℤ
  ask : ℤ

-- The spread, in ticks.
def Quote.spread (q : Quote) : ℤ := q.ask - q.bid

-- Sign convention: a trade of signed quantity `qty` (qty > 0 buys) at price `px`
-- changes cash by -(qty * px) (and position by +qty).
def cashChange (qty px : ℤ) : ℤ := -(qty * px)

-- Round trip of `n` lots: buy `n` at the ask, then sell them (qty = -n) at the bid.
def roundTrip (q : Quote) (n : ℕ) : ℤ :=
  cashChange (n : ℤ) q.ask + cashChange (-(n : ℤ)) q.bid
-- END SPEC

/- SKELETON · roundTrip_eq_neg_spread
  1. Unfold `roundTrip`, `cashChange` and `Quote.spread` in one step:       R1
  2. Both sides are now ring expressions in `↑n`, `q.ask`, `q.bid`:          R2
-/
-- BEGIN SPEC
theorem roundTrip_eq_neg_spread (q : Quote) (n : ℕ) :
    roundTrip q n = -((n : ℤ) * q.spread) :=
-- END SPEC
  by
    unfold roundTrip cashChange Quote.spread
    ring

/- SKELETON · roundTrip_neg
  1. Replace `roundTrip q n` by the first theorem:          rw [roundTrip_eq_neg_spread]
  2. `-x < 0` → `0 < x`:                                                     R3
  3. A positive product → two positive factors:                              R4
  4. First goal `0 < ↑n`, from `hn : 0 < n`:                                 R5
  5. Second goal `0 < q.spread`: unfold it, then turn it into `h`:           R1, R6
-/
-- BEGIN SPEC
theorem roundTrip_neg (q : Quote) (n : ℕ) (h : q.bid < q.ask) (hn : 0 < n) :
    roundTrip q n < 0 :=
-- END SPEC
  by
    rw [roundTrip_eq_neg_spread, neg_lt_zero]
    apply mul_pos
    · exact_mod_cast hn
    · unfold Quote.spread
      rw [sub_pos]
      exact h

end E178

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything in `roundTrip` is a definition. Unfold them all and look at what is left (R1): it is
    plain algebra in three unknowns, `↑n`, `q.ask` and `q.bid`.
H2. The first theorem is one `unfold` and one `ring` (R1, R2). For the second, do not unfold
    `roundTrip` again: rewrite with the first theorem, then show the product `↑n * q.spread` is
    positive (R3, R4).
H3. `rw [roundTrip_eq_neg_spread, neg_lt_zero]; apply mul_pos`, then `exact_mod_cast hn` for
    `0 < ↑n` and `unfold Quote.spread; rw [sub_pos]; exact h` for `0 < q.spread`.
-/
