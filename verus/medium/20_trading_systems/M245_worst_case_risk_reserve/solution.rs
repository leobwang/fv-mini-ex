// M245 | Worst-case exposure reserve | 15-20 min | #[verifier::type_invariant] on a &mut self struct, use_type_invariant(&*self), pub closed spec fn observers, invariant checked at each field assignment, i128 widening, pre-trade risk limit
// GOAL
//   A pre-trade risk gate for one stock. All quantities are integer shares. position is the
//   shares held now (an i64: > 0 long, < 0 short). open_buys and open_sells are the shares in
//   the trader's resting orders that have not filled yet. Risk counts every open order as if it
//   fills (the worst case): if all open buys fill, the position becomes position + open_buys;
//   if all open sells fill, position - open_sells. The gate's type invariant keeps both worst
//   cases within the limits, position + open_buys <= max_long and position - open_sells >=
//   -max_short, with max_long, max_short <= 10^9. The fields are private: contracts read them
//   through the observers position(), open_buys(), open_sells(), max_long(), max_short().
//     try_reserve(side, qty)  a new order of qty <= 10^9 shares asks for room. ok is true exactly
//                             when the worst case after adding qty stays within that side's
//                             limit (reaching the limit is allowed). If ok, qty joins that side's
//                             open total; if not, nothing changes.
//     on_fill(side, qty)      qty shares of that side's open orders fill (qty <= its open
//                             total): they leave the open total and enter the position (a Buy
//                             adds qty, a Sell subtracts it).
//     on_cancel(side, qty)    qty open shares of that side are cancelled (qty <= its open
//                             total): they leave the open total.
//   The limits never change, and neither does any total the GOAL does not name.
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · try_reserve
  1. First line: proof { use_type_invariant(&*self); }. Until then the invariant of the gate
     you are handed is not known (only the ranges of the field types are). With it every field
     is bounded (|position| <= 10^9, each open total <= 2 * 10^9), so `open + qty` cannot
     overflow, and the new value's invariant can be built from the old one.                 R1
  2. The ensures read the fields only through the observers (R2). Inside this file their
     bodies are known: self.open_buys() is self.open_buys as int.                             R2
  3. One exec match on side, as in E140. In each arm, an if / else whose test is that side's
     ensures formula, computed exactly: widen the i64 and the u64s to i128, where no sum or
     difference overflows and a negative bound is fine (`-(x as i128)`). W1's test is a strict
     upper bound; check each side's comparison against the ensures, not against W1.          R4 W1
  4. Accepted: one assignment, that side's open total plus qty. Verus checks the invariant
     right after it; the test you just passed is what that check needs. Rejected: assign
     nothing.                                                                              R3 W1
  Checkpoints. Without step 1: "possible arithmetic underflow/overflow" on
  `self.open_buys + qty` (✘ `(mut_ref_current(self)).open_buys + qty < 18446744073709551616`;
  mut_ref_current(self) is self's current value) and "value may fail to meet its declared
  type invariant after assignment" on `self.open_buys`. With the Buy test written as a u64
  room, `qty <= self.max_long - self.open_buys`: "possible arithmetic underflow/overflow" on
  that line (✘ `0 <= … max_long - … open_buys`: a short position lets open_buys exceed
  max_long), and the same type invariant error, because that room ignores the position.
  With < in place of <= in the Buy test: "postcondition not satisfied" on the `ok <==>`
  clause.
*/
// BEGIN SPEC
#[derive(Clone, Copy)]
pub enum Side {
    Buy,
    Sell,
}

pub struct RiskGate {
    position: i64,
    open_buys: u64,
    open_sells: u64,
    max_long: u64,
    max_short: u64,
}

impl RiskGate {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.max_long <= 1_000_000_000
        &&& self.max_short <= 1_000_000_000
        &&& self.position + self.open_buys <= self.max_long
        &&& self.position - self.open_sells >= -self.max_short
    }

    pub closed spec fn position(self) -> int {
        self.position as int
    }

    pub closed spec fn open_buys(self) -> int {
        self.open_buys as int
    }

    pub closed spec fn open_sells(self) -> int {
        self.open_sells as int
    }

    pub closed spec fn max_long(self) -> int {
        self.max_long as int
    }

    pub closed spec fn max_short(self) -> int {
        self.max_short as int
    }

    pub fn try_reserve(&mut self, side: Side, qty: u64) -> (ok: bool)
        requires
            qty <= 1_000_000_000,
        ensures
            ok <==> match side {
                Side::Buy => old(self).position() + old(self).open_buys() + qty <= old(self).max_long(),
                Side::Sell => old(self).position() - old(self).open_sells() - qty >= -old(self).max_short(),
            },
            final(self).position() == old(self).position(),
            final(self).max_long() == old(self).max_long(),
            final(self).max_short() == old(self).max_short(),
            ok && (side matches Side::Buy) ==> final(self).open_buys() == old(self).open_buys() + qty
                && final(self).open_sells() == old(self).open_sells(),
            ok && (side matches Side::Sell) ==> final(self).open_sells() == old(self).open_sells() + qty
                && final(self).open_buys() == old(self).open_buys(),
            !ok ==> final(self).open_buys() == old(self).open_buys()
                && final(self).open_sells() == old(self).open_sells(),
// END SPEC
    {
        // WHY: the invariant of the gate you are handed is not known until you ask for it.
        proof { use_type_invariant(&*self); }
        match side {
            Side::Buy => {
                // WHY: in u64, max_long - open_buys underflows when the position is short.
                if (self.position as i128) + (self.open_buys as i128) + (qty as i128) <= self.max_long as i128 {
                    self.open_buys = self.open_buys + qty;
                    true
                } else {
                    false
                }
            }
            Side::Sell => {
                if (self.position as i128) - (self.open_sells as i128) - (qty as i128) >= -(self.max_short as i128) {
                    self.open_sells = self.open_sells + qty;
                    true
                } else {
                    false
                }
            }
        }
    }

    /* SKELETON · on_fill
      1. use_type_invariant(&*self) first, as in try_reserve.                                 R1
      2. One match on side. Each arm changes two fields, the open total and the position, and
         Verus checks the invariant after EACH assignment, not only at the end (R3). A fill
         leaves its own side's worst case unchanged (a Buy keeps position + open_buys) and
         moves the other side's away from its limit (a Buy raises position - open_sells), but
         a half-done update need not be a valid gate: check both conjuncts and pick, in each
         arm, the order whose middle state still satisfies the invariant. (A whole-struct
         assignment `*self = RiskGate { .. };` is checked once, on the finished value, so
         there the order does not matter; this skeleton assigns the fields one at a time.)     R3
      3. `qty as i64` is exact here: by step 1, qty <= the open total <= 2 * 10^9.            R1
      Checkpoints. With the Buy arm's position assigned first: "value may fail to meet its
      declared type invariant after assignment" on `self.position`, ✘ `position + open_buys
      <= max_long` in the tree (written with `(mut_ref_current(self)).` before each field).
      Without step 1: the same error on the Buy arm's first assignment (`self.open_buys`),
      "possible arithmetic underflow/overflow" on `self.position + qty as i64`, and the note
      "recommendation not met: value may be out of range of the target type" on each
      `qty as i64`.
    */
// BEGIN SPEC
    pub fn on_fill(&mut self, side: Side, qty: u64)
        requires
            match side {
                Side::Buy => qty <= old(self).open_buys(),
                Side::Sell => qty <= old(self).open_sells(),
            },
        ensures
            final(self).max_long() == old(self).max_long(),
            final(self).max_short() == old(self).max_short(),
            (side matches Side::Buy) ==> final(self).position() == old(self).position() + qty
                && final(self).open_buys() == old(self).open_buys() - qty
                && final(self).open_sells() == old(self).open_sells(),
            (side matches Side::Sell) ==> final(self).position() == old(self).position() - qty
                && final(self).open_sells() == old(self).open_sells() - qty
                && final(self).open_buys() == old(self).open_buys(),
// END SPEC
    {
        proof { use_type_invariant(&*self); }
        match side {
            Side::Buy => {
                // WHY: the invariant is checked after each assignment: release the open shares
                // first; raising the position first would exceed max_long in between.
                self.open_buys = self.open_buys - qty;
                self.position = self.position + qty as i64;
            }
            Side::Sell => {
                self.open_sells = self.open_sells - qty;
                self.position = self.position - qty as i64;
            }
        }
    }

    /* SKELETON · on_cancel
      1. use_type_invariant(&*self) first.                                                    R1
      2. One match on side; each arm is one assignment, the open total minus qty. A cancel
         only lowers the worst case, so the invariant check after it (R3) follows from the
         old invariant.                                                                       R3
      Checkpoints. Without step 1: "value may fail to meet its declared type invariant after
      assignment" on `self.open_buys` and on `self.open_sells`.
    */
// BEGIN SPEC
    pub fn on_cancel(&mut self, side: Side, qty: u64)
        requires
            match side {
                Side::Buy => qty <= old(self).open_buys(),
                Side::Sell => qty <= old(self).open_sells(),
            },
        ensures
            final(self).position() == old(self).position(),
            final(self).max_long() == old(self).max_long(),
            final(self).max_short() == old(self).max_short(),
            (side matches Side::Buy) ==> final(self).open_buys() == old(self).open_buys() - qty
                && final(self).open_sells() == old(self).open_sells(),
            (side matches Side::Sell) ==> final(self).open_sells() == old(self).open_sells() - qty
                && final(self).open_buys() == old(self).open_buys(),
// END SPEC
    {
        proof { use_type_invariant(&*self); }
        match side {
            Side::Buy => {
                self.open_buys = self.open_buys - qty;
            }
            Side::Sell => {
                self.open_sells = self.open_sells - qty;
            }
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every method starts by asking for the invariant (R1). After that, each field assignment is
    its own invariant check (R3), so what matters is what you assign, and in which order.
H2. try_reserve is W1 once per side, each with its own bound: an exact i128 test (R4), then
    one assignment. Buy is an upper limit that may be reached (<=); Sell is a lower one (>=).
    on_cancel is one subtraction per side. on_fill moves qty from the open total into the
    position; of the two orders, only one passes through a valid gate (R3).
H3. on_fill's Buy arm (the Sell arm is the same shape, with `self.position - qty as i64`):
        self.open_buys = self.open_buys - qty;
        self.position = self.position + qty as i64;
    try_reserve's Buy test:
        (self.position as i128) + (self.open_buys as i128) + (qty as i128) <= self.max_long as i128
*/
