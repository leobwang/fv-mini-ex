// M187 | Market, IOC, FOK and post-only | 10-15 min | datatypes, match, filtered sum, head-first recursion, snoc lemma, for loop, nat subtraction, order types, trading systems
// GOAL
//   A buy order arrives at the ask (sell) side of a limit order book. Each resting ask is an
//   Order(id, owner, px, qty, ts): order id and owning trader (both unused here), limit price
//   px in integer ticks, size qty in integer lots, arrival timestamp ts. AskSorted(asks) says the side is in priority order: lower price
//   first and, at equal price, earlier ts first, so asks[0] is the best (lowest) ask. The buy
//   order has a limit price limit and a size qty; it may trade against every ask priced at or
//   below limit, at that ask's price. Avail(asks, limit) is the number of lots those asks hold
//   (the liquidity open to the order), SumQ(asks) the lots on the whole side, and
//   Crosses(asks, limit) says some ask is priced at or below limit (the order would trade).
//   Min(a, b) is the smaller of a and b. The order's type (its time in force, TIF) decides:
//     GTC (good-till-cancel)      fill what is available; the rest RESTS on the bid side
//     IOC (immediate-or-cancel)   fill what is available; cancel the rest
//     FOK (fill-or-kill)          fill all qty if that much is available, else nothing
//     Market                      no price limit: fill against the whole side; cancel the rest
//     PostOnly                    never trade: rejected if it Crosses, otherwise rest all qty
//   Write Accept. It returns filled (lots traded now), rests (lots put on the bid side) and
//   rejected. Only PostOnly may reject, and a rejected order neither fills nor rests. Only the
//   quantities are decided here; which asks fill is the matching engine's job, later in this
//   topic. Avail and SumQ are ghost functions (specs, invariants and asserts may use them,
//   code may not), so the code computes both in a loop over asks.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Accept
  1. Two running totals, both nat and both starting at 0, and one loop over the whole side:
     for i := 0 to |asks|. avail adds asks[i].qty only when asks[i].px <= limit; total adds
     it always.                                                                            R3, W1
  2. Two invariants: each total is its ghost function on the part already scanned,
       avail == Avail(asks[..i], limit)      and the same shape for total and SumQ.        R3
     (Steps 3-5 are for this prefix shape. The suffix shape, what is left plus what is added
     is the whole, avail + Avail(asks[i..], limit) == Avail(asks, limit) and the same for
     total, follows the head-first recursion and needs no step: skip 3-5.)                 R3
  3. Avail and SumQ peel off the FRONT; the prefix loop adds at the BACK. So the prefix
     invariants are not maintained by themselves: write a snoc lemma (snoc: add one element
     at the back, s + [x]; outside the spec, any name) with parameters s, x and limit, for
     both functions: the sum over s + [x] is the sum over s plus x's share. Prove it by
     induction on s. Its one step is R1's extensionality assert; the recursive call is
     optional, since Dafny's automatic induction adds it (no {:induction false}).          R1, W1
  4. In the loop body, before updating the totals: R2's assert, writing asks[..i + 1] as
     asks[..i] + [asks[i]], and a call of your lemma at asks[..i], asks[i] and limit.      R2, W1
  5. After the loop the invariants hold at i = |asks|, about asks[..|asks|]. One more
     extensionality assert makes that asks.                                                R3
  6. rejected := false; then `match tif` with all five cases, each assigning filled and
     rests (you may call Min in code). For GTC, rests is qty - filled: a nat, because
     filled <= qty is known from Min.                                                      R4, W2
  7. The PostOnly case looks at the best ask only: asks nonempty and asks[0].px <= limit.
     The Crosses ensures then needs no step: AskSorted carries asks[0]'s price to every
     ask, as in R5.                                                                        R5
  Checkpoints (try each on a copy with tools/check-file <copy>; they are for the prefix
  shape). Without the lemma's
  extensionality assert: two errors in the lemma, "a postcondition could not be proved on
  this return path", one per ensures. Without the step-4 assert, or without the lemma call:
  "this invariant could not be proved to be maintained by the loop" on both invariants.
  Without the step-5 assert: "4 errors", the postcondition error on the GTC, IOC, FOK and
  Market ensures. A case that does not assign rests: the postcondition error on that case's
  ensures, plus "out-parameter 'rests', which is subject to definite-assignment rules, might
  be uninitialized at this return point". rests := qty - avail for GTC: "value does not
  satisfy the subset constraints of 'nat'" (qty = 2 with 5 lots available gives -3). FOK as
  Min(qty, avail): the postcondition error on the FOK ensures (qty = 5 with 3 lots available
  must fill 0, not 3). PostOnly testing asks[0].px < limit: the postcondition error on the
  PostOnly ensures (a best ask exactly at limit would trade, so the order must be rejected).
*/

// BEGIN SPEC
datatype Order = Order(id: nat, owner: nat, px: int, qty: nat, ts: nat)

predicate AskBefore(a: Order, b: Order) {
  a.px < b.px || (a.px == b.px && a.ts < b.ts)
}

predicate AskSorted(s: seq<Order>) {
  forall i, j :: 0 <= i < j < |s| ==> AskBefore(s[i], s[j])
}

datatype TIF = GTC | IOC | FOK | PostOnly | Market

ghost function SumQ(s: seq<Order>): nat {
  if |s| == 0 then 0 else s[0].qty + SumQ(s[1..])
}

ghost function Avail(s: seq<Order>, limit: int): nat {
  if |s| == 0 then 0 else (if s[0].px <= limit then s[0].qty else 0) + Avail(s[1..], limit)
}

predicate Crosses(s: seq<Order>, limit: int) {
  exists k :: 0 <= k < |s| && s[k].px <= limit
}

function Min(a: nat, b: nat): nat { if a <= b then a else b }

method Accept(asks: seq<Order>, limit: int, qty: nat, tif: TIF)
  returns (filled: nat, rests: nat, rejected: bool)
  requires AskSorted(asks)
  ensures tif != PostOnly ==> !rejected
  ensures rejected ==> (filled == 0 && rests == 0)
  ensures tif == GTC ==> (filled == Min(qty, Avail(asks, limit)) && rests == qty - filled)
  ensures tif == IOC ==> (filled == Min(qty, Avail(asks, limit)) && rests == 0)
  ensures tif == FOK ==> (filled == (if Avail(asks, limit) >= qty then qty else 0) && rests == 0)
  ensures tif == Market ==> (filled == Min(qty, SumQ(asks)) && rests == 0)
  ensures tif == PostOnly ==> (filled == 0 && (rejected <==> Crosses(asks, limit)))
  ensures (tif == PostOnly && !rejected) ==> rests == qty
// END SPEC
{
  var avail: nat := 0;
  var total: nat := 0;
  for i := 0 to |asks|
    invariant avail == Avail(asks[..i], limit)
    invariant total == SumQ(asks[..i])
  {
    // WHY: Avail and SumQ unfold at the front; the loop adds at the back.
    assert asks[..i + 1] == asks[..i] + [asks[i]];
    SumsSnoc(asks[..i], asks[i], limit);
    if asks[i].px <= limit { avail := avail + asks[i].qty; }
    total := total + asks[i].qty;
  }
  assert asks[..|asks|] == asks;
  rejected := false;
  match tif
  case GTC => filled := Min(qty, avail); rests := qty - filled;
  case IOC => filled := Min(qty, avail); rests := 0;
  case FOK => filled := if avail >= qty then qty else 0; rests := 0;
  case Market => filled := Min(qty, total); rests := 0;
  case PostOnly =>
    filled := 0;
    if |asks| > 0 && asks[0].px <= limit { rejected := true; rests := 0; }
    else { rests := qty; }
}

lemma SumsSnoc(s: seq<Order>, x: Order, limit: int)
  ensures Avail(s + [x], limit) == Avail(s, limit) + (if x.px <= limit then x.qty else 0)
  ensures SumQ(s + [x]) == SumQ(s) + x.qty
{
  if |s| > 0 {
    assert (s + [x])[1..] == s[1..] + [x];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compute both sums in ONE loop from the front (R3, W1). With prefix invariants on asks[..i]
    it needs a snoc lemma for head-first sums (R1) called on the prefix (R2); with suffix
    invariants on asks[i..] (R3_rest) it needs no lemma. Then a match on tif (R4), with
    rejected false unless PostOnly sets it.
H2. Invariants: avail == Avail(asks[..i], limit) and total == SumQ(asks[..i]). Your lemma, for
    s and x: Avail(s + [x], limit) is Avail(s, limit) plus x.qty if x.px <= limit (else plus
    0), and SumQ(s + [x]) == SumQ(s) + x.qty. Its body is W1_snoc's.
H3. Loop body first:  assert asks[..i + 1] == asks[..i] + [asks[i]];  then the lemma call at
    (asks[..i], asks[i], limit). After the loop:  assert asks[..|asks|] == asks;
    FOK:       filled := if avail >= qty then qty else 0;  rests := 0;
    PostOnly:  filled := 0; if |asks| > 0 && asks[0].px <= limit { rejected := true;
               rests := 0; } else { rests := qty; }
*/
