// M290 | Market order sweep | 15-20 min | datatypes, datatype update, while loop, early return, two balance invariants, fold direction, nat local, market order, trading systems [R59]
// GOAL
//   The ask (sell) side of a limit order book. An Order has an id, an owner (account index), a
//   limit price px in integer ticks, a quantity qty in integer lots and a priority timestamp ts.
//   asks is in price-time priority (AskSorted): a LOWER price first, at equal price the earlier
//   ts first (AskBefore). Live says every resting order has qty > 0. A market buy for n lots
//   arrives. It has no price limit: it takes the asks from the front, each at that ask's own
//   (resting) price, until it has n lots or the book is empty. Lots the book cannot supply are
//   dropped; a market order never rests. Write SweepMarket. It returns
//     fills  the trades, in order. Fill(id, px, qty) is a trade of qty lots with order id at price
//            px. PriorityFills: fills[k] is with asks[k], and every fill but the last takes all of
//            its order's lots. The last one may be a partial fill (fewer lots than the order has).
//     rest   the ask side afterwards. Remaining: the filled orders are gone, but after a partial
//            last fill that order stays at the front with its qty reduced.
//   SumF(fills), the lots bought, is the smaller of n and the lots on the book, SumQ(asks); lots
//   bought plus lots left are the lots there were; and no fill is priced above an order left.
//   SumQ and SumF are ghost: specs, invariants and asserts may use them, code may not. SumQ peels
//   off the FIRST order, SumF the LAST fill. n may be 0. rest is again AskSorted and Live; that
//   follows from Remaining, so it is not a separate ensures.
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · SweepMarket
  1. Start with no fills, the lots still wanted in `var left: nat := n;` (write the type) and
     an index i := 0 of the next ask. Loop while there is an ask and left > 0.              R4, W1
  2. Five invariants, the first three in this order:
       i stays in range:                          i <= |asks|                                  R3
       one fill per ask passed:                   |fills| == i                                 R3
       every ask passed was filled completely:    forall k :: 0 <= k < i ==> fills[k] == …     R3
       the order's balance:  lots bought and lots still wanted make n                      R7, W1
       the book's balance:   lots bought and lots on asks[i..] make SumQ(asks)             R1, W1
  3. In the body, look at asks[i]. If it has MORE lots than left, this is the partial fill:
     append a fill of left lots, set rest to that order with its qty reduced, followed by the
     asks after it, and return. Every ensures is proved at that return.                R5, R6, W2
  4. Otherwise it is filled completely: append the fill, lower left, step i.                    R2
  5. After the loop, rest is the asks from i on.                                               W1
  No assert and no lemma: the book shrinks at the front, where SumQ peels, and fills grows at
  the back, where SumF peels (R1, R2). The Min ensures is R7: two balances, and either left or
  the book ran out. The price ensures needs no step: AskSorted gives it one pair at a time.
  Checkpoints (try each on a copy with tools/check-file <copy>). They are for a plain `return;`
  in step 3. The solution writes `return {:isolate};`, only for speed: the verifier then checks
  that exit apart from the rest, and some of these checkpoints list more errors.
    Without the bound invariant: 5 errors, "index out of range" three times in the
    fills[k] == … invariant, "lower bound out of range" in the book's balance and at step 5.
    Without the length invariant |fills| == i: 5 errors, the postcondition error twice each on
    PriorityFills and Remaining, and "index out of range" at fills[k] in the invariant below it.
    Without the fills[k] == … invariant: 3 errors, the postcondition error twice on PriorityFills
    and once on Remaining.
    Without the order's balance: one error, "a postcondition could not be proved on this return
    path", on SumF(fills) == Min(n, SumQ(asks)). Without the book's balance: that error on the
    Min ensures and on SumF(fills) + SumQ(rest) == SumQ(asks).
    `var left := n;` without the type: the postcondition error on the Min ensures.
    No partial case (step 3 left out): "value does not satisfy the subset constraints of 'nat'"
    where left is lowered (n = 3 against one order of 5 lots gives -2). The same single error if
    the partial case is there but its `return;` is missing: the pass runs on to step 4.
    Partial case also when the order has exactly left lots: the postcondition error on
    Remaining, at the return (n = 5 against 5 lots leaves an order of 0 lots on the book).
    No `left > 0` in the guard: the postcondition error on PriorityFills, at the return (n = 0
    gives a fill of 0 lots).
*/

// BEGIN SPEC
datatype Order = Order(id: nat, owner: nat, px: int, qty: nat, ts: nat)

datatype Fill = Fill(id: nat, px: int, qty: nat)

predicate AskBefore(a: Order, b: Order) {
  a.px < b.px || (a.px == b.px && a.ts < b.ts)
}

predicate AskSorted(s: seq<Order>) {
  forall i, j :: 0 <= i < j < |s| ==> AskBefore(s[i], s[j])
}

predicate Live(s: seq<Order>) {
  forall k :: 0 <= k < |s| ==> s[k].qty > 0
}

ghost function SumQ(s: seq<Order>): nat {
  if |s| == 0 then 0 else s[0].qty + SumQ(s[1..])
}

ghost function SumF(f: seq<Fill>): nat {
  if |f| == 0 then 0 else SumF(f[..|f| - 1]) + f[|f| - 1].qty
}

function Min(a: nat, b: nat): nat { if a <= b then a else b }

// fills[k] trades with asks[k] at its price, for at most its lots; all but the last are full
predicate PriorityFills(asks: seq<Order>, fills: seq<Fill>) {
  && |fills| <= |asks|
  && (forall k :: 0 <= k < |fills| ==>
        (fills[k].id == asks[k].id && fills[k].px == asks[k].px && 0 < fills[k].qty <= asks[k].qty))
  && (forall k :: 0 <= k < |fills| - 1 ==> fills[k].qty == asks[k].qty)
}

// what is left of the asks: the filled ones removed; after a partial last fill, that ask stays
// at the front with its qty reduced
predicate Remaining(asks: seq<Order>, fills: seq<Fill>, rest: seq<Order>) {
  && |fills| <= |asks|
  && (if 0 < |fills| && fills[|fills| - 1].qty < asks[|fills| - 1].qty
      then rest == [asks[|fills| - 1].(qty := asks[|fills| - 1].qty - fills[|fills| - 1].qty)]
                   + asks[|fills|..]
      else rest == asks[|fills|..])
}

method SweepMarket(asks: seq<Order>, n: nat) returns (fills: seq<Fill>, rest: seq<Order>)
  requires AskSorted(asks) && Live(asks)
  ensures PriorityFills(asks, fills)
  ensures Remaining(asks, fills, rest)
  ensures SumF(fills) == Min(n, SumQ(asks))
  ensures SumF(fills) + SumQ(rest) == SumQ(asks)
  ensures forall k, j :: 0 <= k < |fills| && 0 <= j < |rest| ==> fills[k].px <= rest[j].px
// END SPEC
{
  fills := [];
  var left: nat := n;
  var i := 0;
  while i < |asks| && left > 0
    invariant i <= |asks|
    invariant |fills| == i
    invariant forall k :: 0 <= k < i ==> fills[k] == Fill(asks[k].id, asks[k].px, asks[k].qty)
    invariant SumF(fills) + left == n
    invariant SumF(fills) + SumQ(asks[i..]) == SumQ(asks)
  {
    var h := asks[i];
    if h.qty > left {
      fills := fills + [Fill(h.id, h.px, left)];
      rest := [h.(qty := h.qty - left)] + asks[i + 1..];
      // WHY: only for speed. {:isolate} checks the five ensures at this return apart from the loop.
      return {:isolate};
    }
    fills := fills + [Fill(h.id, h.px, h.qty)];
    left := left - h.qty;
    i := i + 1;
  }
  rest := asks[i..];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Walk the asks from the front with an index i and a count left of the lots still wanted (W1).
    Only the last order touched can be filled in part, so treat it as a special case that returns
    at once (R5). In the loop invariants every order passed is then a complete fill (R3).
H2. Keep two balances (W1): SumF(fills) with left, and SumF(fills) with SumQ of what is still on
    the book, asks[i..] (R1). In the partial case the reduced order goes back to the front (R6, W2).
    If the Min ensures fails although both balances hold, check the type of left (R4).
H3. The invariants, in this order:
      invariant i <= |asks|
      invariant |fills| == i
      invariant forall k :: 0 <= k < i ==> fills[k] == Fill(asks[k].id, asks[k].px, asks[k].qty)
      invariant SumF(fills) + left == n
      invariant SumF(fills) + SumQ(asks[i..]) == SumQ(asks)
    In the partial case, with h for asks[i]:  rest := [h.(qty := h.qty - left)] + asks[i + 1..];
*/
