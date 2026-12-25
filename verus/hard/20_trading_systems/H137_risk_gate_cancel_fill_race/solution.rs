// H137 | Risk gate under cancel/fill races | 45-90 min | enum with payload variants, recursive sums over Seq<Slot>, update lemma by induction, learner-written wf with cached counters, lemma call on the old view before Vec::set, reveal_with_fuel on vec![x; 8], &mut self handlers with old/final, nondeterministic event order, i128 limit test, milestones
// GOAL
//   A pre-trade risk gate for one stock that tracks each order. All quantities are integer
//   shares. The gate has 8 order slots; a slot is
//     Free                          no order;
//     Live { side, leaves }         a resting order (side Buy or Sell) with leaves shares open;
//     PendingCancel { side, leaves } the trader asked to cancel it and the exchange has not
//                                   confirmed yet: until the cancel ack, it can still fill.
//   position (i64) is the shares held now (> 0 long, < 0 short). buy_leaves(s) and sell_leaves(s)
//   add up the leaves of the buy and of the sell orders in the slots s, Live AND PendingCancel.
//   The limits max_long and max_short (u64) are the largest long and the largest short position
//   allowed, in shares. safe() says the worst case stays within them: if every open buy fills,
//   position + buy_leaves <= max_long; if every open sell fills, position - sell_leaves >=
//   -max_short.
//   The exchange's events arrive in any order, one handler call each:
//     new_order(i, side, qty)  0 < qty <= 10^9. ok is true exactly when slot i is Free and the
//                              worst case after adding qty stays within that side's limit
//                              (reaching the limit is allowed). If ok, slot i becomes
//                              Live { side, leaves: qty }; if not, nothing changes.
//     on_fill(i, qty)          slot i is Live or PendingCancel and 0 < qty <= its leaves
//                              (fill_ok). A fill cannot be refused: qty leaves the slot and
//                              enters position (+qty for a buy, -qty for a sell), and slot i
//                              becomes after_fill(slot, qty): the same state with leaves - qty,
//                              or Free when that is 0.
//     cancel_request(i)        slot i is Live; it becomes PendingCancel with the same side and
//                              leaves.
//     cancel_ack(i)            slot i is PendingCancel; it becomes Free.
//   The limits never change, and position changes only on a fill. new(max_long, max_short)
//   (both <= 10^9) starts with 8 Free slots and position 0. open_buys and open_sells are
//   counters for wf to tie to the sums, so that no handler scans the slots. wf is yours to
//   write: new must give it, every handler requires it and gives it back, and safe() must hold
//   after every call. In ensures, `x is Free` tests a slot's variant and `x->Live_side` reads
//   the side field of a Live slot.
//   Model: the topic's exchange event model (fills cannot be rejected, no fill after the cancel
//   ack, a cancel ack only for a pending cancel), one stock, one thread. Not modeled: the
//   exchange rejecting a new order, or refusing a cancel (PendingCancel back to Live). Neither
//   would raise the worst case, so leaving them out keeps the gate safe.
//
// GUIDE
//   Entries R1–R5 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The invariant and the functions below each have a SKELETON: the order in which those entries
//   are used, milestones included.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
#[derive(Clone, Copy)]
pub enum Side {
    Buy,
    Sell,
}

#[derive(Clone, Copy)]
pub enum Slot {
    Free,
    Live { side: Side, leaves: u64 },
    PendingCancel { side: Side, leaves: u64 },
}

spec fn buy_of(x: Slot) -> nat {
    match x {
        Slot::Live { side: Side::Buy, leaves } => leaves as nat,
        Slot::PendingCancel { side: Side::Buy, leaves } => leaves as nat,
        _ => 0,
    }
}

spec fn sell_of(x: Slot) -> nat {
    match x {
        Slot::Live { side: Side::Sell, leaves } => leaves as nat,
        Slot::PendingCancel { side: Side::Sell, leaves } => leaves as nat,
        _ => 0,
    }
}

spec fn buy_leaves(s: Seq<Slot>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { buy_leaves(s.drop_last()) + buy_of(s.last()) }
}

spec fn sell_leaves(s: Seq<Slot>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sell_leaves(s.drop_last()) + sell_of(s.last()) }
}

spec fn fill_ok(x: Slot, q: u64) -> bool {
    match x {
        Slot::Live { leaves, .. } => 0 < q <= leaves,
        Slot::PendingCancel { leaves, .. } => 0 < q <= leaves,
        Slot::Free => false,
    }
}

spec fn after_fill(x: Slot, q: u64) -> Slot {
    match x {
        Slot::Live { side, leaves } => if q == leaves { Slot::Free } else { Slot::Live { side, leaves: (leaves - q) as u64 } },
        Slot::PendingCancel { side, leaves } => if q == leaves { Slot::Free } else { Slot::PendingCancel { side, leaves: (leaves - q) as u64 } },
        Slot::Free => Slot::Free,
    }
}

struct Gate {
    slots: Vec<Slot>,
    position: i64,
    open_buys: u64,
    open_sells: u64,
    max_long: u64,
    max_short: u64,
}

impl Gate {
    spec fn safe(&self) -> bool {
        &&& self.position + buy_leaves(self.slots@) <= self.max_long
        &&& self.position - sell_leaves(self.slots@) >= -self.max_short
    }
}
// END SPEC

impl Gate {
    /* SKELETON · wf
      Your invariant: new must give it, every handler requires it and must give it back, and
      safe() must follow from it at every return. The roles of its conjuncts (the formulas are
      yours):
        a. the slot count, so that `self.slots[i]` with i < 8 is in bounds.                     R1
        b. the GOAL's bounds on the limits. With safe() they bound position and the counters,
           so no exec `+` or `-` on them can overflow.
        c. the counters are the cached sums: open_buys is buy_leaves of the slots, open_sells
           is sell_leaves. The frozen sums count PendingCancel too.                             W1
        d. safe() itself.
      The milestone release_on_request_is_unsafe (at the end of the file) shows on two slots why
      c must count PendingCancel. Fuel 3 (2 slots + 1) on each of its sums is enough. Less can
      do for a `>` goal, which never needs the base case: fuel 2 on buy_leaves also verifies,
      while live_buys's `<=` goal needs all 3.                                                  R2
      Checkpoints, each a conjunct deleted from the solution's wf. Without a: "precondition not
      satisfied" at `self.slots[i]`, at `self.slots.set(i, …)` and at each lemma call, in every
      handler. Without b: "possible arithmetic underflow/overflow" on `self.open_buys + qty` and
      `self.open_sells + qty` in new_order and on `self.position + qty as i64` and
      `self.position - qty as i64` in on_fill, and "postcondition not satisfied" on on_fill's
      `final(self).wf()`. Without c: "possible arithmetic underflow/overflow" on every counter
      subtraction in on_fill and cancel_ack, and "postcondition not satisfied" on new_order's
      `final(self).wf()` and `ok <==>` clauses. Without d: "postcondition not satisfied" on
      `final(self).safe()` in all four handlers, and "possible arithmetic underflow/overflow" on
      `self.position + qty as i64` and `self.position - qty as i64` in on_fill.
      In release_on_request_is_unsafe, without the live_buys reveal: "postcondition not
      satisfied" on its ensures, ✘ on the live_buys line.
    */
    spec fn wf(&self) -> bool {
        &&& self.slots.len() == 8
        &&& self.max_long <= 1_000_000_000
        &&& self.max_short <= 1_000_000_000
        &&& self.open_buys == buy_leaves(self.slots@)
        &&& self.open_sells == sell_leaves(self.slots@)
        &&& self.safe()
    }
}

// MILESTONE (optional: change or delete)
// Writing slot i changes each sum by the difference between the new slot and the old one.
proof fn sum_update(s: Seq<Slot>, i: int, x: Slot)
    requires
        0 <= i < s.len(),
    ensures
        buy_leaves(s.update(i, x)) == buy_leaves(s) - buy_of(s[i]) + buy_of(x),
        sell_leaves(s.update(i, x)) == sell_leaves(s) - sell_of(s[i]) + sell_of(x),
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.update(i, x).drop_last() =~= s.drop_last());
    } else {
        sum_update(s.drop_last(), i, x);
        assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));
    }
}

// MILESTONE (optional: change or delete)
// A fill of q on slot i lowers that side's sum by exactly q and leaves the other side's alone.
proof fn fill_moves_leaves(s: Seq<Slot>, i: int, q: u64)
    requires
        0 <= i < s.len(),
        fill_ok(s[i], q),
    ensures
        buy_of(s[i]) > 0 ==> buy_leaves(s.update(i, after_fill(s[i], q))) == buy_leaves(s) - q
            && sell_leaves(s.update(i, after_fill(s[i], q))) == sell_leaves(s),
        sell_of(s[i]) > 0 ==> sell_leaves(s.update(i, after_fill(s[i], q))) == sell_leaves(s) - q
            && buy_leaves(s.update(i, after_fill(s[i], q))) == buy_leaves(s),
{
    // WHY: the whole proof is one instance of the update lemma, at the slot after the fill.
    sum_update(s, i, after_fill(s[i], q));
}

impl Gate {
    /* SKELETON · new
      1. slots: vec![Slot::Free; 8]; both counters and position 0; the limits as given.
      2. The sums of 8 Free slots are 0, but the verifier unfolds buy_leaves one level only.
         Raise the fuel to 9 (8 slots + 1) for buy_leaves and for sell_leaves, in a proof
         block before the return, on the one path the body has.                                 R2
      Checkpoints. With fuel 8 in place of 9: "postcondition not satisfied" on `g.wf()`.
    */
// BEGIN SPEC
    fn new(max_long: u64, max_short: u64) -> (g: Gate)
        requires
            max_long <= 1_000_000_000,
            max_short <= 1_000_000_000,
        ensures
            g.wf(),
            g.slots@ == Seq::new(8, |k: int| Slot::Free),
            g.position == 0,
            g.max_long == max_long,
            g.max_short == max_short,
// END SPEC
    {
        let slots: Vec<Slot> = vec![Slot::Free; 8];
        // WHY: a sum over 8 slots is 8 unfoldings deep; the default fuel is 1.
        proof {
            reveal_with_fuel(buy_leaves, 9);
            reveal_with_fuel(sell_leaves, 9);
        }
        Gate { slots, position: 0, open_buys: 0, open_sells: 0, max_long, max_short }
    }

    /* SKELETON · new_order
      1. Read slot i with a match. Not Free: return false before changing anything.             R5
      2. Name the new slot Live { side, leaves: qty } and, BEFORE writing it, call the milestone
         sum_update on the current self.slots@: its ensures then say that the new sums are the
         old ones plus qty on that side. sum_update itself is R3's induction.                R3 R4
      3. One match on side, as in M245: the test is that side's ensures formula computed in
         i128 with the counter in place of the sum (wf says they are equal). Over the limit:
         return false. Within it: self.slots.set(i, new slot) and that counter + qty.           W1
      Checkpoints. Without the sum_update call, or with it moved after `self.slots.set`:
      "postcondition not satisfied" on `final(self).wf()` and on `final(self).safe()`.
      Rejecting at the limit (`>=` in place of `>` in the Buy test): "postcondition not
      satisfied" on the `ok <==>` clause.
    */
// BEGIN SPEC
    fn new_order(&mut self, i: usize, side: Side, qty: u64) -> (ok: bool)
        requires
            old(self).wf(),
            i < 8,
            0 < qty <= 1_000_000_000,
        ensures
            final(self).wf(),
            final(self).safe(),
            ok <==> (old(self).slots[i as int] is Free && match side {
                Side::Buy => old(self).position + buy_leaves(old(self).slots@) + qty <= old(self).max_long,
                Side::Sell => old(self).position - sell_leaves(old(self).slots@) - qty >= -old(self).max_short,
            }),
            ok ==> final(self).slots@ == old(self).slots@.update(i as int, Slot::Live { side, leaves: qty }),
            !ok ==> final(self).slots@ == old(self).slots@,
            final(self).position == old(self).position,
            final(self).max_long == old(self).max_long,
            final(self).max_short == old(self).max_short,
// END SPEC
    {
        let free = match self.slots[i] {
            Slot::Free => true,
            _ => false,
        };
        if !free {
            return false;
        }
        let new = Slot::Live { side, leaves: qty };
        // WHY: the lemma must see the slots before the write; after it, s[i] is already new.
        proof { sum_update(self.slots@, i as int, new); }
        match side {
            Side::Buy => {
                if (self.position as i128) + (self.open_buys as i128) + (qty as i128) > self.max_long as i128 {
                    return false;
                }
                self.slots.set(i, new);
                self.open_buys = self.open_buys + qty;
            }
            Side::Sell => {
                if (self.position as i128) - (self.open_sells as i128) - (qty as i128) < -(self.max_short as i128) {
                    return false;
                }
                self.slots.set(i, new);
                self.open_sells = self.open_sells + qty;
            }
        }
        true
    }

    /* SKELETON · on_fill
      1. Read slot i with a match that binds side and leaves in the Live and PendingCancel
         arms. The Free arm cannot happen (fill_ok is false there): a bare `return` verifies.   R5
      2. Build after_fill in exec code: Free when qty == leaves, else the same variant with
         leaves - qty.
      3. Call the milestone fill_moves_leaves on the current self.slots@, then set slot i.
         Then one match on side: that counter - qty, and position + qty as i64 (Buy) or
         - qty as i64 (Sell). The lemma's ensures is what makes `counter - qty` safe: the
         side's sum stays a nat. The worst case position + buy_leaves does not move, so safe()
         needs no step.                                                                      R4 W1
      Checkpoints. Without the fill_moves_leaves call: "possible arithmetic underflow/overflow"
      on `self.open_buys - qty` and on `self.open_sells - qty`, and "postcondition not
      satisfied" on `final(self).wf()`.
    */
// BEGIN SPEC
    fn on_fill(&mut self, i: usize, qty: u64)
        requires
            old(self).wf(),
            i < 8,
            fill_ok(old(self).slots[i as int], qty),
        ensures
            final(self).wf(),
            final(self).safe(),
            final(self).slots@ == old(self).slots@.update(i as int, after_fill(old(self).slots[i as int], qty)),
            buy_of(old(self).slots[i as int]) > 0 ==> final(self).position == old(self).position + qty,
            sell_of(old(self).slots[i as int]) > 0 ==> final(self).position == old(self).position - qty,
            final(self).max_long == old(self).max_long,
            final(self).max_short == old(self).max_short,
// END SPEC
    {
        let cur = self.slots[i];
        let (side, leaves) = match cur {
            Slot::Live { side, leaves } => (side, leaves),
            Slot::PendingCancel { side, leaves } => (side, leaves),
            Slot::Free => {
                return;
            }
        };
        let after = if qty == leaves {
            Slot::Free
        } else {
            match cur {
                Slot::PendingCancel { .. } => Slot::PendingCancel { side, leaves: leaves - qty },
                _ => Slot::Live { side, leaves: leaves - qty },
            }
        };
        proof { fill_moves_leaves(self.slots@, i as int, qty); }
        self.slots.set(i, after);
        match side {
            Side::Buy => {
                self.open_buys = self.open_buys - qty;
                self.position = self.position + qty as i64;
            }
            Side::Sell => {
                self.open_sells = self.open_sells - qty;
                self.position = self.position - qty as i64;
            }
        }
    }

    /* SKELETON · cancel_request
      1. if let Live { side, leaves } on slot i. Call sum_update with the PendingCancel slot
         of the same side and leaves, then set slot i.                                       R4 R5
      2. Touch no counter: a pending cancel can still fill, so its leaves stay in the sums, and
         the counters must stay equal to them.
      Checkpoints. Releasing a Buy's leaves here (`self.open_buys = self.open_buys - leaves;`,
      the bug of a race-unaware gate): "postcondition not satisfied" on `final(self).wf()` and
      "possible arithmetic underflow/overflow" on that line. Without the sum_update call:
      "postcondition not satisfied" on `final(self).wf()` and on `final(self).safe()`.
    */
// BEGIN SPEC
    fn cancel_request(&mut self, i: usize)
        requires
            old(self).wf(),
            i < 8,
            old(self).slots[i as int] is Live,
        ensures
            final(self).wf(),
            final(self).safe(),
            final(self).slots@ == old(self).slots@.update(i as int, Slot::PendingCancel {
                side: old(self).slots[i as int]->Live_side,
                leaves: old(self).slots[i as int]->Live_leaves,
            }),
            final(self).position == old(self).position,
            final(self).max_long == old(self).max_long,
            final(self).max_short == old(self).max_short,
// END SPEC
    {
        if let Slot::Live { side, leaves } = self.slots[i] {
            let new = Slot::PendingCancel { side, leaves };
            // WHY: buy_of and sell_of are the same for both slots, so the sums do not move.
            proof { sum_update(self.slots@, i as int, new); }
            self.slots.set(i, new);
        }
    }

    /* SKELETON · cancel_ack
      1. if let PendingCancel { side, leaves } on slot i. Call sum_update with Slot::Free,
         set slot i to Free, then lower that side's counter by leaves.                    R4 R5 W1
      Checkpoints. Without the sum_update call: "possible arithmetic underflow/overflow" on
      `self.open_buys - leaves` and on `self.open_sells - leaves`, and "postcondition not
      satisfied" on `final(self).wf()`.
    */
// BEGIN SPEC
    fn cancel_ack(&mut self, i: usize)
        requires
            old(self).wf(),
            i < 8,
            old(self).slots[i as int] is PendingCancel,
        ensures
            final(self).wf(),
            final(self).safe(),
            final(self).slots@ == old(self).slots@.update(i as int, Slot::Free),
            final(self).position == old(self).position,
            final(self).max_long == old(self).max_long,
            final(self).max_short == old(self).max_short,
// END SPEC
    {
        if let Slot::PendingCancel { side, leaves } = self.slots[i] {
            proof { sum_update(self.slots@, i as int, Slot::Free); }
            self.slots.set(i, Slot::Free);
            match side {
                Side::Buy => {
                    self.open_buys = self.open_buys - leaves;
                }
                Side::Sell => {
                    self.open_sells = self.open_sells - leaves;
                }
            }
        }
    }
}

// MILESTONE (optional: change or delete; release_on_request_is_unsafe uses live_buys)
// Why PendingCancel must count. live_buys counts only the Live buys: what a gate sees if it
// releases a buy's leaves at cancel_request. Two slots, position 0, max_long = 100: a pending
// buy of 60 and a Free slot. By live_buys a new buy of 60 fits (0 + 0 + 60 <= 100). But the
// pending order can still fill, and so can the new one: the worst case after accepting is
// 0 + 120 > 100, which safe() forbids. (Position 0 is left out of the sums below.)
spec fn live_buys(s: Seq<Slot>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        live_buys(s.drop_last()) + match s.last() {
            Slot::Live { side: Side::Buy, leaves } => leaves as nat,
            _ => 0,
        }
    }
}

proof fn release_on_request_is_unsafe()
    ensures
        ({
            let s = seq![Slot::PendingCancel { side: Side::Buy, leaves: 60 }, Slot::Free];
            &&& live_buys(s) + 60 <= 100
            &&& buy_leaves(s.update(1, Slot::Live { side: Side::Buy, leaves: 60 })) > 100
        }),
{
    // WHY: each sum is over 2 slots, so 3 levels of unfolding reach the empty sequence. The
    // WHY: `<=` goal on live_buys needs all 3; the `> 100` goal would do with 2 on buy_leaves.
    reveal_with_fuel(live_buys, 3);
    reveal_with_fuel(buy_leaves, 3);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Tie the counters to the frozen sums in wf (W1), and before every slot write call the update
    lemma on the slots as they are (R4). A pending cancel can still fill, so cancel_request
    changes no sum and no counter.
H2. sum_update is R3's induction on s.len(): the base case is i == s.len() - 1 (the last slot
    is the one written), and otherwise recurse on s.drop_last(). fill_moves_leaves is one
    sum_update call at after_fill(s[i], q). new: vec![Slot::Free; 8] and fuel 9 (R2).
    new_order is M245's i128 test with the counter for the sum.
H3. wf:
        &&& self.slots.len() == 8
        &&& self.max_long <= 1_000_000_000
        &&& self.max_short <= 1_000_000_000
        &&& self.open_buys == buy_leaves(self.slots@)
        &&& self.open_sells == sell_leaves(self.slots@)
        &&& self.safe()
    sum_update:
        if i == s.len() - 1 { assert(s.update(i, x).drop_last() =~= s.drop_last()); }
        else { sum_update(s.drop_last(), i, x);
               assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x)); }
    release_on_request_is_unsafe: reveal_with_fuel(live_buys, 3); reveal_with_fuel(buy_leaves, 3);
    (fuel 3 is enough for both; the `> 100` goal also verifies with fuel 2 on buy_leaves.)
*/
