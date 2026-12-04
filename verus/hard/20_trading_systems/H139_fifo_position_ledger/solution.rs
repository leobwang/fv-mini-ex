// H139 | FIFO position ledger: the books balance | 1-2 h | &mut self with a frozen wf, FIFO loop with a partial front lot, ghost snapshot invariant, front-split induction lemma, bound lemma, nonlinear_arith, i128 money [R60]
// GOAL
//   A long-only position in one instrument, kept FIFO (first in, first out). Prices px are whole
//   ticks (a tick is the smallest price step), quantities qty are whole shares, and money is
//   counted in tick-shares (one tick on one share), so buying qty shares at px costs qty * px.
//   Each buy leaves a lot, Lot { qty, px }; lots holds the open lots, OLDEST FIRST. Over a
//   sequence of lots s, position(s) adds up qty and cost(s) adds up qty * px (both peel off the
//   LAST lot). cash is net cash flow (it starts at 0 with no lots, and goes negative after buys),
//   so realized, which the books tie to it, is the realized PnL (profit and loss locked in by
//   sales); with a starting cash C, realized would be C + the realized PnL. wf, the ledger's
//   frozen invariant: at most 1000 lots, every qty and px > 0, and the books balance:
//   cash + cost(lots) == realized. headroom(x) says -2^96 <= x <= 2^96: a frozen requires that
//   leaves i128 room for one trade.
//   buy(qty, px) appends Lot { qty, px } and pays qty * px out of cash.
//   sell(qty, px) sells qty <= position(lots) shares at px. cash grows by qty * px. The shares
//   come out of the oldest lots first; the last lot touched may be split, and its rest stays at
//   the front at the same px: the new lots are consume_front(lots, qty), with no lot of qty 0.
//   fifo_cost(lots, qty) is what those qty oldest shares cost, and realized grows by
//   qty * px - fifo_cost(lots, qty). Both methods keep wf: the books still balance.
//   Then prove mark_to_market: valued at a market price m, cash + position(lots) * m equals
//   realized + unrealized(lots, m), where unrealized adds up qty * (m - px). Profitability is
//   never claimed; both theorems are accounting identities.
//
// GUIDE
//   Entries R1–R6 and a worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · buy
  1. Name the lots before the change with a ghost let, then push Lot { qty, px }.
  2. cost peels off the last lot, so it unfolds on the new lots only after one step: the new
     lots without their last lot are the old lots (the drop_last =~= step of M037).
  3. Pay: subtract (qty as i128) * (px as i128) from self.cash, after a nonlinear_arith bound
     on qty * px. realized is not assigned, so it keeps its value.                              R1
  Checkpoints (in the trees, mut_ref_future(old(self)) is final(self)). Without the drop_last
  step: "postcondition not satisfied" on final(self).wf(),
  ✘ (mut_ref_future(old(self))).cash + cost((mut_ref_future(old(self))).lots.view()) ==
  (mut_ref_future(old(self))).realized. Without the R1 bound: "possible arithmetic
  underflow/overflow" on the payment, ✘ clip(i128, qty) * clip(i128, px) <
  170141183460469231731687303715884105728.
*/
// BEGIN SPEC
#[derive(Clone, Copy)]
struct Lot {
    qty: u32,
    px: u32,
}

struct Ledger {
    lots: Vec<Lot>,
    cash: i128,
    realized: i128,
}

spec fn position(s: Seq<Lot>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { position(s.drop_last()) + s.last().qty }
}

spec fn cost(s: Seq<Lot>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { cost(s.drop_last()) + s.last().qty * s.last().px }
}

spec fn unrealized(s: Seq<Lot>, m: int) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { unrealized(s.drop_last(), m) + s.last().qty * (m - s.last().px) }
}

spec fn fifo_cost(s: Seq<Lot>, q: int) -> int
    decreases s.len(),
{
    if s.len() == 0 || q <= 0 {
        0
    } else if q <= s[0].qty {
        q * s[0].px
    } else {
        s[0].qty * s[0].px + fifo_cost(s.subrange(1, s.len() as int), q - s[0].qty)
    }
}

spec fn consume_front(s: Seq<Lot>, q: int) -> Seq<Lot>
    decreases s.len(),
{
    if s.len() == 0 || q <= 0 {
        s
    } else if q < s[0].qty {
        s.update(0, Lot { qty: (s[0].qty - q) as u32, px: s[0].px })
    } else {
        consume_front(s.subrange(1, s.len() as int), q - s[0].qty)
    }
}

spec fn headroom(x: i128) -> bool {
    -0x1_0000_0000_0000_0000_0000_0000 <= x <= 0x1_0000_0000_0000_0000_0000_0000
}

impl Ledger {
    spec fn wf(&self) -> bool {
        &&& self.lots.len() <= 1000
        &&& forall|k: int| 0 <= k < self.lots.len() ==> self.lots[k].qty > 0 && self.lots[k].px > 0
        &&& self.cash + cost(self.lots@) == self.realized
    }

    fn buy(&mut self, qty: u32, px: u32)
        requires
            old(self).wf(),
            qty > 0,
            px > 0,
            old(self).lots.len() < 1000,
            headroom(old(self).cash),
        ensures
            final(self).wf(),
            final(self).lots@ == old(self).lots@.push(Lot { qty, px }),
            final(self).cash == old(self).cash - qty * px,
            final(self).realized == old(self).realized,
// END SPEC
    {
        let ghost before = self.lots@;
        self.lots.push(Lot { qty, px });
        // WHY: cost peels off the last lot; this says the last lot of the new lots is the new one.
        assert(self.lots@.drop_last() =~= before);
        assert(qty * px <= 0xFFFF_FFFE_0000_0001) by (nonlinear_arith);
        self.cash = self.cash - (qty as i128) * (px as i128);
    }

    /* SKELETON · sell
      1. Before the loop: a ghost snapshot l0 of the lots; rem: u64, the shares still to sell,
         starting at qty; consumed: i128, the cost of the shares sold so far, starting at 0. Call
         the milestone lemma_cost_bound on l0, so cost(l0) has a bound.                      R4 R3
      2. One loop, while rem > 0, decreases rem. Its invariants, by role:
           the shape part of wf: the length bound, and every lot has qty > 0 and px > 0 (this is
             also what makes every pass lower rem)
           enough shares are left: rem is at most the position of the lots left (so lot 0 exists
             whenever rem > 0)
           what is left ends where the whole sale ends: R4's invariant with consume_front       R4
           the FIFO cost still to come plus consumed is the FIFO cost of the whole sale: the same
             shape with fifo_cost, plus consumed                                                R4
           the books balance during the sale: the cost of the lots left plus consumed is
             cost(l0)                                                                           W1
           the bound on cost(l0), restated (loop isolation): 1000 lots of at most (2^32 - 1)^2
             = 0xFFFF_FFFE_0000_0001 each. The lemma gives l0.len() * 0xFFFF_FFFE_0000_0001, and
             wf's l0.len() <= 1000 turns it into this; a linear step, nothing to add            R3
      3. Body. First the milestones lemma_split_front and lemma_cost_bound on the current lots;
         then copy the front lot f out of self.lots and bound f.qty * f.px.               R2 R3 R1
           f.qty <= rem: the whole lot goes. Add its cost to consumed, take f.qty off rem, and
             remove lot 0.                                                                      W1
           otherwise: rem shares of it go. Bound rem * f.px and add it to consumed; set lot 0 to
             the rest, f.qty - rem shares at f.px; then lemma_split_front on the new lots, R5's
             =~= between the old and the new tail, and multiply out the new front lot's cost
             with nonlinear_arith. Then rem = 0. The position invariant at rem = 0 says only
             0 <= position(new lots); the split of the new lots and the tail =~= give it from
             the old rem <= position(lots), so it needs no lemma of its own.           R1 R5 R2 R6
      4. After the loop: lemma_cost_bound on the lots left, so consumed has a bound; bound
         qty * px (qty is u64 here, so the bound is 0xFFFF_FFFF_FFFF_FFFF * 0xFFFF_FFFF, below
         2^96, not the u32 literal); add qty * px to cash, and qty * px - consumed to
         realized.                                                                           R3 R1
      The milestones are below mark_to_market, outside BEGIN/END SPEC; helpers you add go there
      too.
      Checkpoints (try each on a copy with tools/check-file <copy>). In the trees,
      mut_ref_current(old(self)) is old(self), mut_ref_future(old(self)) is final(self), and
      tmp% is the value of consumed.
      - Without the "every lot > 0" invariant: "decreases not satisfied at end of loop" on the
        while, and "postcondition not satisfied" on final(self).wf(),
        ✘ (mut_ref_future(old(self))).lots.view().index(k).qty > 0 and
        ✘ (mut_ref_future(old(self))).lots.view().index(k).px > 0.
      - Without the consume_front invariant: "postcondition not satisfied" on the
        consume_front clause, ✘ (mut_ref_future(old(self))).lots.view() =~=
        consume_front((mut_ref_current(old(self))).lots.view(), old(qty)).
      - Without the fifo_cost invariant: "postcondition not satisfied" on the realized clause.
      - Without lemma_split_front at the top of the body, or without the R5 =~= in the partial
        branch: "invariant not satisfied at end of loop body" on the position invariant and on
        the books-balance invariant.
      - Without the nonlinear_arith identity for the new front lot's cost: "invariant not
        satisfied at end of loop body" on the books-balance invariant.
      - Without lemma_cost_bound at the top of the body: "possible arithmetic
        underflow/overflow" on both additions to consumed, ✘ tmp% + clip(i128, clip(i128,
        f.qty) * clip(i128, f.px)) < 170141183460469231731687303715884105728.
      - Without lemma_cost_bound after the loop: "possible arithmetic underflow/overflow" on
        the update of self.realized.
    */
// BEGIN SPEC
    fn sell(&mut self, qty: u64, px: u32)
        requires
            old(self).wf(),
            qty <= position(old(self).lots@),
            headroom(old(self).cash),
            headroom(old(self).realized),
        ensures
            final(self).wf(),
            final(self).lots@ == consume_front(old(self).lots@, qty as int),
            final(self).cash == old(self).cash + qty * px,
            final(self).realized == old(self).realized + qty * px - fifo_cost(old(self).lots@, qty as int),
// END SPEC
    {
        let ghost l0 = self.lots@;
        let mut rem: u64 = qty;
        let mut consumed: i128 = 0;
        proof { lemma_cost_bound(l0); }
        while rem > 0
            invariant
                self.lots.len() <= 1000,
                // WHY: also the termination argument: a lot of qty 0 would leave rem as it is.
                forall|k: int| 0 <= k < self.lots.len() ==> self.lots[k].qty > 0 && self.lots[k].px > 0,
                rem <= position(self.lots@),
                consume_front(self.lots@, rem as int) == consume_front(l0, qty as int),
                consumed + fifo_cost(self.lots@, rem as int) == fifo_cost(l0, qty as int),
                cost(self.lots@) + consumed == cost(l0),
                // WHY: known before the loop, hidden inside it (loop isolation); consumed's bound.
                cost(l0) <= 1000 * 0xFFFF_FFFE_0000_0001,
            decreases rem,
        {
            proof { lemma_split_front(self.lots@); }
            proof { lemma_cost_bound(self.lots@); }
            let f = self.lots[0];
            assert(f.qty * f.px <= 0xFFFF_FFFE_0000_0001) by (nonlinear_arith);
            if (f.qty as u64) <= rem {
                consumed = consumed + (f.qty as i128) * (f.px as i128);
                rem = rem - f.qty as u64;
                self.lots.remove(0);
            } else {
                assert(rem * f.px <= f.qty * f.px) by (nonlinear_arith) requires rem < f.qty;
                consumed = consumed + (rem as i128) * (f.px as i128);
                let ghost before = self.lots@;
                self.lots.set(0, Lot { qty: f.qty - rem as u32, px: f.px });
                proof { lemma_split_front(self.lots@); }
                // WHY: the tails are equal entry by entry, but cost(tail) is compared as a term.
                assert(self.lots@.subrange(1, self.lots.len() as int) =~= before.subrange(1, before.len() as int));
                assert((f.qty - rem) * f.px == f.qty * f.px - rem * f.px) by (nonlinear_arith);
                rem = 0;
            }
        }
        proof { lemma_cost_bound(self.lots@); }
        assert(qty * px <= 0xFFFF_FFFF_FFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith);
        self.cash = self.cash + (qty as i128) * (px as i128);
        self.realized = self.realized + (qty as i128) * (px as i128) - consumed;
    }
}

/* SKELETON · mark_to_market
  1. One call: the milestone lemma_unrealized on l.lots@ turns unrealized into
     position * m - cost; wf's balance clause does the rest.                                    R6
  Checkpoint. With an empty body: "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn mark_to_market(l: Ledger, m: int)
    requires
        l.wf(),
    ensures
        l.cash + position(l.lots@) * m == l.realized + unrealized(l.lots@, m),
// END SPEC
{
    lemma_unrealized(l.lots@, m);
}

// MILESTONE (optional: change or delete)
// cost and position peeled off from the FRONT: the first lot, plus the rest (R2).
proof fn lemma_split_front(s: Seq<Lot>)
    requires
        s.len() > 0,
    ensures
        cost(s) == s[0].qty * s[0].px + cost(s.subrange(1, s.len() as int)),
        position(s) == s[0].qty + position(s.subrange(1, s.len() as int)),
    decreases s.len(),
{
    if s.len() > 1 {
        lemma_split_front(s.drop_last());
        // WHY: "drop the first, then the last" is "drop the last, then the first".
        assert(s.drop_last().subrange(1, s.len() - 1) =~= s.subrange(1, s.len() as int).drop_last());
    } else {
        assert(s.drop_last() =~= Seq::<Lot>::empty());
        assert(s.subrange(1, 1) =~= Seq::<Lot>::empty());
    }
}

// MILESTONE (optional: change or delete)
// A cost is never negative and at most (2^32 - 1)^2 per lot (R3, R1).
proof fn lemma_cost_bound(s: Seq<Lot>)
    ensures
        0 <= cost(s) <= s.len() * 0xFFFF_FFFE_0000_0001,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_cost_bound(s.drop_last());
        assert(0 <= s.last().qty * s.last().px <= 0xFFFF_FFFE_0000_0001) by (nonlinear_arith);
    }
}

// MILESTONE (optional: change or delete)
// The unrealized PnL is the market value of the position minus its cost (R6).
proof fn lemma_unrealized(s: Seq<Lot>, m: int)
    ensures
        unrealized(s, m) == position(s) * m - cost(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_unrealized(s.drop_last(), m);
        let l = s.last();
        assert(l.qty * (m - l.px) == l.qty * m - l.qty * l.px) by (nonlinear_arith);
        assert((position(s.drop_last()) + l.qty) * m == position(s.drop_last()) * m + l.qty * m)
            by (nonlinear_arith);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start with the milestones: lemma_split_front is R2 with two sums, lemma_cost_bound is R3 with
    an R1 bound on the last lot's product, lemma_unrealized is R6 with one more identity. buy is
    a push plus the drop_last step; mark_to_market is one call. sell is W1 with a partial front
    lot and an exec running cost.
H2. sell's loop keeps three "nothing changes about the end result" facts (R4, W1):
    consume_front of what is left, fifo_cost of what is left plus consumed, and cost of what is
    left plus consumed. Call lemma_split_front and lemma_cost_bound on the current lots at the
    top of each pass. In the partial branch the new front lot changes cost: split the new lots
    again, show the tails are equal (R5), and multiply out (f.qty - rem) * f.px (R6).
H3. let ghost l0 = self.lots@; let mut rem: u64 = qty; let mut consumed: i128 = 0;
    proof { lemma_cost_bound(l0); }
    while rem > 0
        invariant
            self.lots.len() <= 1000,
            forall|k: int| 0 <= k < self.lots.len() ==> self.lots[k].qty > 0 && self.lots[k].px > 0,
            rem <= position(self.lots@),
            consume_front(self.lots@, rem as int) == consume_front(l0, qty as int),
            consumed + fifo_cost(self.lots@, rem as int) == fifo_cost(l0, qty as int),
            cost(self.lots@) + consumed == cost(l0),
            cost(l0) <= 1000 * 0xFFFF_FFFE_0000_0001,
        decreases rem,
    lemma_split_front's step: recurse on s.drop_last(), then
    assert(s.drop_last().subrange(1, s.len() - 1) =~= s.subrange(1, s.len() as int).drop_last());
    and for one lot, s.drop_last() and s.subrange(1, 1) are both =~= Seq::<Lot>::empty().
*/
