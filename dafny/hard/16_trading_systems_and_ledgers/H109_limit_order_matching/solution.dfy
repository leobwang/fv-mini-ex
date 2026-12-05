// H109 | Limit order matching | 30-60 min | datatypes, while loop, early return, partial fill, sum-split lemma, induction, method contracts, multiset, price-time priority, matching engine, trading systems
// GOAL
//   One step of an exchange's matching engine: an incoming limit buy order o meets the book. A
//   limit order book holds resting (passive) orders on two sides: bids (buy orders) and asks
//   (sell orders). An Order has an id, an owner (account index), a limit price px in integer
//   ticks, a quantity qty in integer lots and a priority timestamp ts (the exchange's arrival
//   sequence number). The bid side is BidSorted: a higher price first, at equal price the
//   earlier ts first (Before). The ask side is AskSorted: a LOWER price first, then the earlier
//   ts (AskBefore). Live(s): every resting order has qty > 0. Uncrossed(bids, asks): the best
//   bid bids[0] is priced below the best ask asks[0], or a side is empty. o (the aggressor)
//   trades with the asks from the front while they are priced at most o.px and o has lots left.
//   Each trade is a Fill(id, px, qty): the resting ask's id, the RESTING ask's price (the maker's
//   price, never o's) and the lots traded. Every fill but the last takes the whole ask; the last
//   may take part of one, which then stays at the front of asks' with its qty reduced
//   (PriorityFills, Remaining). rem is what is left of o. If rem > 0, no ask priced at or below
//   o.px is left, and o rests on the bid side as o.(qty := rem) (o with only qty changed), in
//   price-time priority. o is newer than every resting bid (the precondition bids[k].ts < o.ts
//   for every k), so it goes behind the bids at its own price. Lots are conserved: o.qty ==
//   SumF(fills) + rem and SumQ(asks) == SumQ(asks') + SumF(fills), where SumQ and SumF total the
//   lots of a sequence and are defined from its LAST element. Splitting SumQ at an index (the
//   milestone SumQSplit) is a lemma you derive from an append lemma proved by induction. The
//   book after the step is sorted, live and uncrossed. multiset(s) counts how often each order
//   occurs in s. Write ProcessBuy; the three milestones after it split the work, in file
//   order, into SumQSplit, the sweep of the asks (Sweep) and the bid insert (InsertBid).
//
// GUIDE
//   Entries R1–R5 and W1–W3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · ProcessBuy
  Prove the milestones first; they sit after ProcessBuy, in this order.
  1. SumQSplit (milestone 1). State an append lemma of your own, SumQAppend(s, t) with
     ensures SumQ(s + t) == SumQ(s) + SumQ(t), and prove it as R2 does: induction on t, a body
     if |t| == 0 { … } else { … } with an extensionality step in each branch. SumQSplit is then
     W2: SumQAppend at the two slices, and s written as them.                         R2, W2
  2. Sweep (milestone 2): fills, left := [], qty, and one scan loop from i := 0 while i < |asks|,
     asks[i] is priced at most limit, and left > 0.                                  M184 R4
  3. Invariants, the bound i <= |asks| FIRST, then:
       one fill per ask passed:                 |fills| == i
       each the full fill of that ask:          forall k :: 0 <= k < i ==> …
         (fills[k] is the Fill of asks[k]'s id, price and qty, and that price is <= limit)
       the fills total the asks passed:         SumF(fills) == SumQ(…)
       o's lots are conserved:                  qty == … + left
  4. In the body, the partial case first: asks[i] holds more than left. Append its fill of left
     lots, set rest to asks[i] reduced by left followed by asks[i + 1..], set left to 0, and
     return right there: this fill is the last. Before that return the conservation ensures
     needs SumQSplit three times: asks at i, asks[i..] at 1 and rest at 1 (W3). No
     extensionality step for the slices asks[i..][..1], asks[i..][1..] or rest[..1]: the
     three calls are enough. The other ensures need no step.                         R3, W3
     Otherwise a full fill: the R1 step for asks[..i + 1], append the fill, subtract its lots
     from left, i := i + 1.                                                           R1, W1
  5. After the loop rest := asks[i..], and SumQSplit at i gives the conservation ensures. No
     step for the left > 0 ensures: the negated guard says i == |asks| or asks[i] is priced
     above limit.
  6. InsertBid (milestone 3): M184's scan and insert. From i := 0 while i < |s| and s[i] is
     priced at or above o.px (equal prices are older, so they stay ahead), then
     r := s[..i] + [o] + s[i..]. Two invariants, the bound i <= |s| FIRST, then every order
     passed is priced at or above o.px (forall k :: 0 <= k < i ==> …). No step for any ensures:
     BidSorted(r) and Live(r) follow from those, the ts precondition and Live(s). It returns
     the slot i, and its Live ensures spares ProcessBuy from proving Live(bids') through the
     slices.                                                                            M184
  7. ProcessBuy: call Sweep at o.px and o.qty; rem and asks' are its left and rest. If rem > 0,
     insert o.(qty := rem) with InsertBid and split bids at the slot it returns (R5); else
     bids' := bids. ProcessBuy knows only the milestones' ensures (R4). No step for sortedness,
     Live and Uncrossed: the new best ask is some asks[j], priced at least asks[0].px by
     AskSorted, and the new best bid is bids[0] or o.                                  R4, R5
  Checkpoints (try each on a copy with tools/check-file <copy>). An error on the return path at
  the end of a method is reported at the method's OPENING brace {, with the ensures as related
  location; one at a return inside the loop is reported at that return. In SumQAppend (with
  step 1's if/else body), without one of the two extensionality steps (remove one at a time;
  with both gone only the else-branch error is shown): "a postcondition could not be proved on
  this return path" on its ensures, reported at the brace that opens the failing branch
  (if |t| == 0 { for the base step, } else { for the step case). Its recursive call is
  optional: Dafny's automatic induction supplies it (R2 turns that off). In Sweep, without the
  R1 step: "this invariant could not be proved to be maintained by the loop" on the SumF
  invariant. Without the bound invariant: "index
  out of range" four times in the full-fill invariant, and "upper bound below lower bound or above
  length of sequence" in the SumF invariant. Without the SumQSplit call after the loop, or any one
  of the three before the return: the postcondition error on the SumQ ensures. Without left > 0 in
  the guard: the postcondition error at the return in the loop, on PriorityFills, related location
  its first forall (qty = 3 against asks of 3 and 2 lots, both priced <= limit: the second pass
  appends a fill of 0 lots). Partial case on asks[i].qty >= left: the postcondition error at that
  return on Remaining, related location its else branch (qty = 5 against one ask of 5 lots: an
  order with 0 lots is left at the front). Guard asks[i].px < limit: the postcondition error at
  Sweep's opening brace on the left > 0 ensures (one ask priced exactly limit is left unfilled,
  though it crosses). In ProcessBuy, without the R5 step: the postcondition error on the multiset
  ensures. Without Live in InsertBid's ensures: ProcessBuy costs about twelve times the verifier's
  work proving Live(bids') through the slices; it passes your limit but runs out of resources at
  half of it, so keep Live. In InsertBid, without the priced-at-or-above invariant: the
  postcondition error at its opening brace on BidSorted(r), related location the forall of
  BidSorted.
*/

// BEGIN SPEC
datatype Order = Order(id: nat, owner: nat, px: int, qty: nat, ts: nat)

datatype Fill = Fill(id: nat, px: int, qty: nat)

predicate Before(a: Order, b: Order) {
  a.px > b.px || (a.px == b.px && a.ts < b.ts)
}

predicate BidSorted(s: seq<Order>) {
  forall i, j :: 0 <= i < j < |s| ==> Before(s[i], s[j])
}

predicate AskBefore(a: Order, b: Order) {
  a.px < b.px || (a.px == b.px && a.ts < b.ts)
}

predicate AskSorted(s: seq<Order>) {
  forall i, j :: 0 <= i < j < |s| ==> AskBefore(s[i], s[j])
}

predicate Live(s: seq<Order>) {
  forall k :: 0 <= k < |s| ==> s[k].qty > 0
}

predicate Uncrossed(bids: seq<Order>, asks: seq<Order>) {
  |bids| == 0 || |asks| == 0 || bids[0].px < asks[0].px
}

ghost function SumQ(s: seq<Order>): nat {
  if |s| == 0 then 0 else SumQ(s[..|s| - 1]) + s[|s| - 1].qty
}

ghost function SumF(f: seq<Fill>): nat {
  if |f| == 0 then 0 else SumF(f[..|f| - 1]) + f[|f| - 1].qty
}

// fills[k] trades with asks[k] at its price (<= limit), at most its lots; all but the last are full
predicate PriorityFills(asks: seq<Order>, fills: seq<Fill>, limit: int) {
  && |fills| <= |asks|
  && (forall k :: 0 <= k < |fills| ==>
        (fills[k].id == asks[k].id && fills[k].px == asks[k].px && asks[k].px <= limit
         && 0 < fills[k].qty <= asks[k].qty))
  && (forall k :: 0 <= k < |fills| - 1 ==> fills[k].qty == asks[k].qty)
}

// what is left of the asks: the filled ones removed; after a partial last fill, that ask stays
// at the front with its qty reduced
predicate Remaining(asks: seq<Order>, fills: seq<Fill>, asks': seq<Order>) {
  && |fills| <= |asks|
  && (if 0 < |fills| && fills[|fills| - 1].qty < asks[|fills| - 1].qty
      then asks' == [asks[|fills| - 1].(qty := asks[|fills| - 1].qty - fills[|fills| - 1].qty)]
                    + asks[|fills|..]
      else asks' == asks[|fills|..])
}

method ProcessBuy(bids: seq<Order>, asks: seq<Order>, o: Order)
  returns (fills: seq<Fill>, rem: nat, bids': seq<Order>, asks': seq<Order>)
  requires BidSorted(bids) && AskSorted(asks) && Live(bids) && Live(asks)
  requires Uncrossed(bids, asks)
  requires forall k :: 0 <= k < |bids| ==> bids[k].ts < o.ts
  requires o.qty > 0
  ensures PriorityFills(asks, fills, o.px)
  ensures Remaining(asks, fills, asks')
  ensures o.qty == SumF(fills) + rem
  ensures SumQ(asks) == SumQ(asks') + SumF(fills)
  ensures rem > 0 ==> (|asks'| == 0 || asks'[0].px > o.px)
  ensures rem > 0 ==> multiset(bids') == multiset(bids) + multiset{o.(qty := rem)}
  ensures rem == 0 ==> bids' == bids
  ensures BidSorted(bids') && AskSorted(asks') && Live(bids') && Live(asks')
  ensures Uncrossed(bids', asks')
// END SPEC
{
  var rest, left;
  fills, rest, left := Sweep(asks, o.px, o.qty);
  rem, asks' := left, rest;
  if rem > 0 {
    var i;
    bids', i := InsertBid(bids, o.(qty := rem));
    assert bids == bids[..i] + bids[i..];
  } else {
    bids' := bids;
  }
}

lemma SumQAppend(s: seq<Order>, t: seq<Order>)
  ensures SumQ(s + t) == SumQ(s) + SumQ(t)
{
  if |t| == 0 {
    assert s + t == s;
  } else {
    SumQAppend(s, t[..|t| - 1]);
    assert (s + t)[..|s + t| - 1] == s + t[..|t| - 1];
  }
}

// MILESTONE (optional: change or delete)
// SumQ splits at any index k.
lemma SumQSplit(s: seq<Order>, k: nat)
  requires k <= |s|
  ensures SumQ(s) == SumQ(s[..k]) + SumQ(s[k..])
{
  SumQAppend(s[..k], s[k..]);
  assert s == s[..k] + s[k..];
}

// MILESTONE (optional: change or delete)
// The buy's sweep of the asks at a limit price: the fills, what is left of the asks, the lots
// left over. Everything ProcessBuy says about the ask side, with o.px for limit and o.qty for qty.
method Sweep(asks: seq<Order>, limit: int, qty: nat) returns (fills: seq<Fill>, rest: seq<Order>, left: nat)
  requires Live(asks)
  ensures PriorityFills(asks, fills, limit)
  ensures Remaining(asks, fills, rest)
  ensures qty == SumF(fills) + left
  ensures SumQ(asks) == SumQ(rest) + SumF(fills)
  ensures left > 0 ==> rest == asks[|fills|..] && (|rest| == 0 || rest[0].px > limit)
{
  fills, left := [], qty;
  var i := 0;
  while i < |asks| && asks[i].px <= limit && left > 0
    invariant i <= |asks|
    invariant |fills| == i
    invariant forall k :: 0 <= k < i ==> fills[k] == Fill(asks[k].id, asks[k].px, asks[k].qty) && asks[k].px <= limit
    invariant SumF(fills) == SumQ(asks[..i])
    invariant qty == SumF(fills) + left
  {
    if asks[i].qty > left {
      // WHY: a partial fill is the last one: asks[i] stays at the front with its lots reduced.
      fills := fills + [Fill(asks[i].id, asks[i].px, left)];
      rest := [asks[i].(qty := asks[i].qty - left)] + asks[i + 1..];
      SumQSplit(asks, i);
      SumQSplit(asks[i..], 1);
      SumQSplit(rest, 1);
      left := 0;
      return;
    }
    assert asks[..i + 1][..i] == asks[..i];
    fills := fills + [Fill(asks[i].id, asks[i].px, asks[i].qty)];
    left := left - asks[i].qty;
    i := i + 1;
  }
  rest := asks[i..];
  SumQSplit(asks, i);
}

// MILESTONE (optional: change or delete)
// M184's insert, returning the slot i too, and keeping the side live.
method InsertBid(s: seq<Order>, o: Order) returns (r: seq<Order>, i: nat)
  requires BidSorted(s) && Live(s) && o.qty > 0
  requires forall k :: 0 <= k < |s| ==> s[k].ts < o.ts
  ensures i <= |s| && r == s[..i] + [o] + s[i..]
  ensures BidSorted(r) && Live(r)
{
  i := 0;
  while i < |s| && s[i].px >= o.px
    invariant i <= |s|
    invariant forall k :: 0 <= k < i ==> s[k].px >= o.px
  {
    i := i + 1;
  }
  r := s[..i] + [o] + s[i..];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three milestones, then ProcessBuy only calls them (R4). SumQSplit comes from an append lemma
    (R2, W2). Sweep is one scan of the asks with an early return for the partial fill (R3, W1).
    InsertBid is M184's insert.
H2. Sweep's invariants: the bound, one fill per ask passed, each the full fill of its ask at a
    price <= limit, SumF(fills) == SumQ(asks[..i]), and qty == SumF(fills) + left. The partial
    branch calls SumQSplit three times before its return (W3); after the loop, once at i. In
    ProcessBuy, split bids at InsertBid's slot for the multiset (R5).
H3. Sweep's invariants, in this order:
      invariant i <= |asks|
      invariant |fills| == i
      invariant forall k :: 0 <= k < i ==> fills[k] == Fill(asks[k].id, asks[k].px, asks[k].qty) && asks[k].px <= limit
      invariant SumF(fills) == SumQ(asks[..i])
      invariant qty == SumF(fills) + left
    In the partial branch (asks[i].qty > left), just before its return:
      SumQSplit(asks, i); SumQSplit(asks[i..], 1); SumQSplit(rest, 1);
    The helper for milestone 1, proved as R2:
      lemma SumQAppend(s: seq<Order>, t: seq<Order>) ensures SumQ(s + t) == SumQ(s) + SumQ(t)
*/
