// M191 | FIFO lots and the PnL identity | 15-20 min | datatypes, ghost functions, head-first sums, loop with a partial head, conserved-quantity invariant, termination, induction lemma, sequence extensionality, FIFO accounting, trading systems [R60]
// GOAL
//   A long position in one instrument, accounted FIFO (first in, first out). Prices are ints in
//   ticks (the market's smallest price step), quantities nat, money = price * quantity. A lot
//   Lot(px, qty) is one purchase of qty units at px; the position is a seq of lots, OLDEST FIRST,
//   each with qty > 0 (Live). Pos(lots) is the units held, Cost(lots) the cost basis (sum of
//   px * qty), realized the realized PnL (profit locked in by sales). The ledger identity
//   cash == realized - Cost(lots) holds at the empty start; Sell and BuyKeepsLedger keep it.
//   Write Sell(lots, cash, realized, p, q): sell q <= Pos(lots) units at price p (long-only, no
//   short sales). Cash grows by p * q; the units come out of the OLDEST lots, and the last lot
//   touched may be split, its rest staying at the front at the same px. FifoTail(lots, r) says
//   r is the end of lots, except that r's first lot may have a smaller qty (same px). A unit sold
//   out of a lot bought at px realizes p - px: the ensures say it through the identity,
//   realized2 - Cost(lots2) == cash2.
//   Cost, Pos and Unrealized are ghost (specs may use them, code may not call them), so realized2
//   is accumulated in the loop. (A compiled copy of Cost plus a lemma that it equals Cost would
//   also pass, but it skips the ledger invariant this problem is about.)
//   Then prove MarkToMarket: at a market price m, cash + Pos(lots) * m == realized +
//   Unrealized(lots, m), the unrealized PnL being the sum of (m - px) * qty. It carries
//   {:induction false}: Dafny does not try an induction by itself, so make the recursive call.
//   Last, prove BuyKeepsLedger, the buy side: a buy of qty > 0 units at px appends the lot
//   Lot(px, qty) at the END (the newest) and pays px * qty out of cash; realized does not change.
//   The lots stay Live, Pos grows by qty and the ledger identity still holds. It is
//   {:induction false} too.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Sell and each lemma below have a SKELETON: the order in which those entries are used.

/* SKELETON · Sell
  1. Locals: lots2 := lots and realized2 := realized (the loop updates both), and the units
     still to sell, rem, DECLARED nat: var rem: nat := q;                                      R1
  2. One loop, while rem > 0. Each pass takes the oldest lot h := lots2[0]:
       h.qty <= rem: all of h is sold; drop it (lots2[1..]) and take h.qty off rem;
       otherwise:    rem units of h are sold; the rest of h goes back at the front,
                     [Lot(h.px, …)] + lots2[1..], and rem becomes 0.
     Both branches add (p - h.px) * (the units sold out of h) to realized2.                 R2, W1
  3. Four invariants (the order does not matter here):
       every lot left is live (also what makes each pass lower rem):  Live(lots2)          R3
       units: held plus already sold (q - rem) is the starting position Pos(lots);
              written without the subtraction:       Pos(lots2) + q == …                   R4, W1
         (it also proves lots2 nonempty in the body: Pos(lots2) >= rem > 0)                 R2
       the shape: the FifoTail ensures itself, true at lots2 == lots
       the ledger: the identity, with the cash of the units sold so far,
                                                     realized2 - Cost(lots2) == cash + …   R4, W1
     Keeping them needs no step: the head-first sums unfold by themselves on lots2[1..] and on
     [x] + t (R2), and both branches keep FifoTail with no step.
  4. After the loop, cash2 := cash + p * q. No step: every ensures is an invariant at rem == 0.
  Checkpoints (try each on a copy with tools/check-file <copy>).
  - Without the Live invariant: two errors, "a postcondition could not be proved on this return
    path" on Live(lots2) (related location: Live's body), and "cannot prove termination; try
    supplying a decreases clause for the loop" on the while (a qty-0 lot would leave rem as is).
  - Without the units invariant: the postcondition error on the Pos ensures, and "index out of
    range" at lots2[0].
  - Without the FifoTail invariant: the postcondition error on FifoTail(lots, lots2), four
    times, one per clause of FifoTail's body.
  - Without the ledger invariant: the postcondition error on the last ensures.
  - var rem := q; with no type: the postcondition error on the Pos ensures. Here rem is
    inferred int, so after the loop only rem <= 0 is known, not rem == 0.
  - The test h.qty < rem instead of h.qty <= rem: "this invariant could not be proved to be
    maintained by the loop" on Live(lots2). Selling q = 5 out of [Lot(10, 5)] takes the split
    branch and leaves Lot(10, 0).
  - Splitting to Lot(h.px, rem): the same error on the units invariant (q = 2 out of
    [Lot(10, 5)] must leave Lot(10, 3), not Lot(10, 2)).
*/

// BEGIN SPEC
datatype Lot = Lot(px: int, qty: nat)

ghost function Cost(s: seq<Lot>): int {
  if |s| == 0 then 0 else s[0].px * s[0].qty + Cost(s[1..])
}

ghost function Pos(s: seq<Lot>): nat {
  if |s| == 0 then 0 else s[0].qty + Pos(s[1..])
}

predicate Live(s: seq<Lot>) {
  forall k :: 0 <= k < |s| ==> s[k].qty > 0
}

predicate FifoTail(lots: seq<Lot>, r: seq<Lot>) {
  var j := |lots| - |r|;
  j >= 0 &&
  (|r| > 0 ==> (r[0].px == lots[j].px && r[0].qty <= lots[j].qty && r[1..] == lots[j + 1..]))
}

method Sell(lots: seq<Lot>, cash: int, realized: int, p: int, q: nat)
  returns (lots2: seq<Lot>, cash2: int, realized2: int)
  requires Live(lots)
  requires q <= Pos(lots)
  requires cash == realized - Cost(lots)
  ensures cash2 == cash + p * q
  ensures Pos(lots2) == Pos(lots) - q
  ensures Live(lots2)
  ensures FifoTail(lots, lots2)
  ensures realized2 - Cost(lots2) == cash2
// END SPEC
{
  lots2 := lots;
  realized2 := realized;
  var rem: nat := q;  // WHY: untyped, rem is inferred int, and rem == 0 is unknown after the loop
  while rem > 0
    invariant Live(lots2)
    invariant Pos(lots2) + q == Pos(lots) + rem
    invariant FifoTail(lots, lots2)
    invariant realized2 - Cost(lots2) == cash + p * (q - rem)
  {
    var h := lots2[0];
    if h.qty <= rem {
      realized2 := realized2 + (p - h.px) * h.qty;
      rem := rem - h.qty;
      lots2 := lots2[1..];
    } else {
      realized2 := realized2 + (p - h.px) * rem;
      lots2 := [Lot(h.px, h.qty - rem)] + lots2[1..];
      rem := 0;
    }
  }
  cash2 := cash + p * q;
}

/* SKELETON · MarkToMarket
  1. Induction on lots: when |lots| > 0, call MarkToMarket on lots[1..].                      R5
     The call has a precondition, the identity for lots[1..], and cash does not satisfy it in
     general: Cost(lots[1..]) is Cost(lots) minus the first lot's cost. Pass the cash that does
     satisfy it, and keep realized and m.                                                   R5, W2
  2. The rest needs no step: Cost, Pos and Unrealized unfold one lot by themselves (R2), and
     the products (qty + Pos(…)) * m and (m - px) * qty multiply out by themselves here.      W2
  Checkpoints (try each on a copy with tools/check-file <copy>). An empty body: "a
  postcondition could not be proved on this return path" on the ensures. The recursive call
  with the same cash: "a precondition for this call could not be proved", with the related
  location at the requires.
*/

// BEGIN SPEC
ghost function Unrealized(s: seq<Lot>, m: int): int {
  if |s| == 0 then 0 else (m - s[0].px) * s[0].qty + Unrealized(s[1..], m)
}

lemma {:induction false} MarkToMarket(lots: seq<Lot>, cash: int, realized: int, m: int)
  requires cash == realized - Cost(lots)
  ensures cash + Pos(lots) * m == realized + Unrealized(lots, m)
// END SPEC
{
  if |lots| > 0 {
    // WHY: the identity for lots[1..] holds at a different cash: the first lot's cost added back
    MarkToMarket(lots[1..], cash + lots[0].px * lots[0].qty, realized, m);
  }
}

/* SKELETON · BuyKeepsLedger
  1. Induction on lots again: when |lots| > 0, the recursive call on lots[1..], with the cash
     that satisfies its precondition; realized, px and qty stay as they are.                R5, W2
  2. The call speaks of lots[1..] + [the new lot], but the sums of lots + [the new lot] unfold to
     its own tail, (lots + [the new lot])[1..]. Assert that the two sequences are equal.       R6
  The Live ensures needs no step.
  Checkpoints (try each on a copy with tools/check-file <copy>).
  - An empty body, the call without the assert, or the assert without the call: two errors, "a
    postcondition could not be proved on this return path", on the Pos ensures and on the last
    ensures.
  - The recursive call with the same cash: "a precondition for this call could not be proved",
    with the related location at the requires on cash.
*/

// BEGIN SPEC
lemma {:induction false} BuyKeepsLedger(lots: seq<Lot>, cash: int, realized: int, px: int, qty: nat)
  requires Live(lots)
  requires qty > 0
  requires cash == realized - Cost(lots)
  ensures Live(lots + [Lot(px, qty)])
  ensures Pos(lots + [Lot(px, qty)]) == Pos(lots) + qty
  ensures cash - px * qty == realized - Cost(lots + [Lot(px, qty)])
// END SPEC
{
  if |lots| > 0 {
    BuyKeepsLedger(lots[1..], cash + lots[0].px * lots[0].qty, realized, px, qty);
    // WHY: the sums unfold to the left side's tail; the call above speaks of the right side
    assert (lots + [Lot(px, qty)])[1..] == lots[1..] + [Lot(px, qty)];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Sell is one loop over the units still to sell, eating the oldest lot each pass and
    splitting it when it is bigger than what is left to sell (R2, W1). MarkToMarket is an
    induction on lots (R5), and so is BuyKeepsLedger: the lot is appended at the end, but the
    sums peel off the front (R6).
H2. Declare rem: nat (R1). Four invariants: Live (R3), the units count, FifoTail, and the ledger
    identity with the cash of the units sold so far (R4, W1). In MarkToMarket the recursive call
    takes a different cash, the one that satisfies its precondition (R5, W2).
    BuyKeepsLedger makes the same kind of call, plus one assert of a sequence equality (R6).
H3. invariant Live(lots2)
    invariant Pos(lots2) + q == Pos(lots) + rem
    invariant FifoTail(lots, lots2)
    invariant realized2 - Cost(lots2) == cash + p * (q - rem)
    and, in MarkToMarket: MarkToMarket(lots[1..], cash + lots[0].px * lots[0].qty, realized, m);
    in BuyKeepsLedger, after the call on lots[1..] with that same cash:
    assert (lots + [Lot(px, qty)])[1..] == lots[1..] + [Lot(px, qty)];
*/
