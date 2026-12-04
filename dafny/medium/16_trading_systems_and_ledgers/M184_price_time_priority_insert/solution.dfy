// M184 | Price-time priority insert | 5-10 min | datatypes, two-key order, pairwise sortedness, scan loop, slices, multiset
// GOAL
//   One side of a limit order book. An Order has an id, an owner (account index), a limit price
//   px in integer ticks, a quantity qty in integer lots and a priority timestamp ts (the
//   exchange's arrival sequence number). Before(a, b) says a has priority over b on the bid
//   (buy) side: a higher price first, and at equal price the earlier ts first. BidSorted(s) says
//   the bid side s is in priority order: every entry is Before every later one. Write
//   InsertBid(s, o): put the newly arrived order o into the sorted side s. o is newer than every
//   resting order (larger ts), the result is sorted, and it holds exactly the orders of s plus o.
//   So o goes ahead of every lower bid and behind every bid at its own price or higher.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · InsertBid
  1. Find the insertion point i: a while loop from i := 0 that steps past every order o must stay
     behind. An order at o's own price stays ahead too: it is older (R1). So the guard is
     "i < |s| and s[i]'s price is at least o's".                                               R4, R1
  2. Two invariants, the bound first (Dafny checks each invariant using only those above it):
       i stays in range:                         i <= |s|                                      R4
       every order passed so far stays ahead:   forall k :: 0 <= k < i ==> …                   R4
  3. After the loop the negated guard says i == |s|, or s[i] bids below o. BidSorted(s) gives
     the same for every order from i on: one pair at a time, no step needed.                   R2, W1
  4. r := the orders before i, then o, then the orders from i on. BidSorted(r) then needs no
     step: inside each slice the pairs come from BidSorted(s), and the pairs across o come from
     step 2 with the timestamp precondition, and from step 3.                                  R3
  5. The multiset ensures needs s written as the two slices you used.                          R5
  Checkpoints (try each on a copy with tools/check-file <copy>). Steps 1–5 without the second
  invariant: one error, "a postcondition could not be proved on this return path", on
  BidSorted(r), with a related location in BidSorted's body. Without the bound invariant: "index
  out of range" in the second invariant, and "upper bound below lower bound or above length of
  sequence" at the first slice of r. Without the R5 step: the postcondition error on the multiset
  ensures. Stepping past only higher prices (o ahead of its own price level): the postcondition
  error on BidSorted(r).
*/

// BEGIN SPEC
datatype Order = Order(id: nat, owner: nat, px: int, qty: nat, ts: nat)

predicate Before(a: Order, b: Order) {
  a.px > b.px || (a.px == b.px && a.ts < b.ts)
}

predicate BidSorted(s: seq<Order>) {
  forall i, j :: 0 <= i < j < |s| ==> Before(s[i], s[j])
}

method InsertBid(s: seq<Order>, o: Order) returns (r: seq<Order>)
  requires BidSorted(s)
  requires forall k :: 0 <= k < |s| ==> s[k].ts < o.ts
  ensures BidSorted(r)
  ensures multiset(r) == multiset(s) + multiset{o}
// END SPEC
{
  var i := 0;
  while i < |s| && s[i].px >= o.px
    invariant i <= |s|
    invariant forall k :: 0 <= k < i ==> s[k].px >= o.px
  {
    i := i + 1;
  }
  r := s[..i] + [o] + s[i..];
  assert s == s[..i] + s[i..];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Find the insertion point first, with a scan from the front (R4, W1), then build r from the
    two slices of s around it (R3). The timestamp precondition decides where o goes among the
    orders at its own price (R1).
H2. Scan while s[i].px >= o.px: equal prices stay ahead because they are older. Invariants: the
    bound, and "every order passed has a price at least o's" (R4). After the loop BidSorted(r) is
    automatic; the multiset ensures needs the R5 split of s.
H3. The two invariants, in this order:
      invariant i <= |s|
      invariant forall k :: 0 <= k < i ==> s[k].px >= o.px
    After the loop, r is the cheatsheet's "insert x at position i" row, and the multiset needs
    the "split multiset(s) along slices" row.
*/
