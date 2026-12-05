/- E179 | Trading at the mark does not change marked wealth | 2-3 min | structure, mark-to-market, Int cast to ℚ, push_cast, ring, sub_self, mathlib
GOAL
  An `Account` holds `cash : ℚ` and a signed position `pos : ℤ` in lots (`pos > 0` long). Sign
  convention: `a.trade qty px` trades `qty : ℤ` lots at price `px : ℚ`, and `qty > 0` buys (cash falls
  by `qty * px`, the position rises by `qty`). `wealth a m = a.cash + a.pos * m` values the position at
  the mark price `m : ℚ` (prices are in ticks; ℚ so that a mark such as the mid `(bid + ask) / 2` fits).
  Prove that a trade changes marked wealth by `qty * (m - px)`, so a trade at the mark leaves it unchanged.

GUIDE
  Entries R1–R5: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E179

-- BEGIN SPEC
/-- A trading account: `cash` in price units and a signed position `pos` in lots
(`pos > 0` long, `pos < 0` short). -/
structure Account where
  cash : ℚ
  pos : ℤ

/-- Trade the signed quantity `qty` (lots) at price `px` (ticks). Sign convention: `qty > 0` buys,
so cash falls by `qty * px` and the position rises by `qty`; `qty < 0` sells. -/
def Account.trade (a : Account) (qty : ℤ) (px : ℚ) : Account :=
  ⟨a.cash - qty * px, a.pos + qty⟩

/-- Mark-to-market wealth: cash plus the position valued at the mark price `m`. -/
def wealth (a : Account) (m : ℚ) : ℚ :=
  a.cash + a.pos * m
-- END SPEC

/- SKELETON · wealth_trade
  1. Unfold `wealth` and `Account.trade`; the field projections reduce:      R1
  2. Push the ℤ → ℚ casts through `+`, so `↑(a.pos + qty)` splits:           R2
  3. Close the ring identity:                                                ring
-/
-- BEGIN SPEC
theorem wealth_trade (a : Account) (qty : ℤ) (px m : ℚ) :
    wealth (a.trade qty px) m = wealth a m + qty * (m - px) :=
-- END SPEC
  by
    simp only [wealth, Account.trade]
    -- WHY: `ring` treats `↑(a.pos + qty)` as an atom; split the cast first.
    push_cast
    ring

/- SKELETON · wealth_trade_at_mark
  1. Rewrite with `wealth_trade` (here `px` is `m`):                         rw [wealth_trade]
  2. `m - m` → `0`, then `qty * 0` → `0`, then `w + 0` → `w`:                R3 → R4 → R5
-/
-- BEGIN SPEC
theorem wealth_trade_at_mark (a : Account) (qty : ℤ) (m : ℚ) :
    wealth (a.trade qty m) m = wealth a m :=
-- END SPEC
  by
    rw [wealth_trade, sub_self, mul_zero, add_zero]

end E179

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both sides are polynomials in `a.cash`, `a.pos`, `qty`, `px` and `m` once the definitions are
    unfolded. The only obstacle is the cast `↑(a.pos + qty)`, which `ring` treats as one opaque atom.
    The second theorem is the first one at `px = m`.
H2. `simp only [wealth, Account.trade]` (R1), then `push_cast` (R2) turns `↑(a.pos + qty)` into
    `↑a.pos + ↑qty`; now `ring` closes it. For the corollary, reuse `wealth_trade` and simplify
    `qty * (m - m)` with R3, R4, R5.
H3. `simp only [wealth, Account.trade]; push_cast; ring` and
    `rw [wealth_trade, sub_self, mul_zero, add_zero]`.
-/
