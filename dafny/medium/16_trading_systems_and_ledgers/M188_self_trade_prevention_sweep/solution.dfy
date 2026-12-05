// M188 | Self-trade prevention modes | 15-20 min | datatypes, while loop, break, partition loop, multiset, guarded invariant, GIVEN SumQAppend, self-trade prevention, trading systems
// GOAL
//   The ask (sell) side of a limit order book. An Order has an id, an owner (account index), a
//   limit price px in integer ticks, a quantity qty in integer lots and a priority timestamp ts.
//   asks is AskSorted: a LOWER price first, at equal price the earlier ts first (AskBefore, the
//   mirror of M184's bid side). Trader T sends a buy at limit price L with no size cap (a sweep);
//   this incoming buy is the aggressor. It trades with (fills) every resting ask priced at or
//   below L. Those asks are the crossing prefix asks[..k], where CrossEnd(asks, L, k): every ask
//   before k is priced <= L, and asks[k] (if any) is priced > L. Some of them may be T's own
//   (owner == T), and a trade of T with itself (a self-trade) is forbidden. Self-trade
//   prevention (STP) says who loses there. Sweep returns fills (the asks T traded with),
//   cancelled (the resting asks STP cancelled), rest (the ask side left on the book after the
//   sweep) and aggrCancelled (true when STP cancelled the incoming buy itself):
//     CancelResting    T's resting order is cancelled and the sweep goes on: every crossing ask
//                      is filled (owner != T) or cancelled (owner == T), so k is
//                      |fills| + |cancelled|; rest == asks[k..], so nothing left crosses L, and
//                      aggrCancelled is false. Here fills and cancelled are pinned as multisets
//                      only: their order is free.
//     CancelAggressor  let j be the index of T's first own order in the crossing prefix
//                      asks[..k] (j == k if there is none). The aggressor is cancelled there:
//                      fills == asks[..j], nothing is cancelled, rest == asks[j..] (T's order and
//                      everything after it stay), and aggrCancelled is true exactly when j < k.
//                      In the ensures j is written |fills|.
//   Write Sweep. In both modes no fill is with T, every fill is priced <= L, and the quantity
//   balances: SumQ(asks) == SumQ(fills) + SumQ(cancelled) + SumQ(rest), where SumQ(s) is the
//   total qty of s (defined from its LAST element). multiset(s) counts how often each order
//   occurs in s, so a multiset equation says "the same orders, in any order". SumQAppend
//   (SumQ of a concatenation is the sum of the SumQs) is GIVEN below the method, already proved.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Sweep
  1. Start with fills, cancelled := [], [] and aggrCancelled := false, then ONE scan loop
     over the crossing prefix: while i < |asks| and asks[i]'s price is at most L.          M184 R4
  2. Invariants, the bound i <= |asks| FIRST, then:
       every ask passed crosses L:          forall k :: 0 <= k < i ==> …                   M184 R4
       every fill is not T's and is <= L:   forall k :: 0 <= k < |fills| ==> …
       every cancelled order is T's:        forall k :: 0 <= k < |cancelled| ==> …
       the outputs hold asks[..i]:          multiset(…) + multiset(…) == …                      R2
       their lengths add up to i:           |…| + |…| == i                                      R3
       their quantities add up:             SumQ(…) + SumQ(…) == …                              R4
       in CancelAggressor mode nothing is cancelled and fills is exactly asks[..i]:
       an invariant guarded by mode == CancelAggressor ==> …                                    R5
  3. In the body, first R2's extensionality step, written with asks in place of s: that one
     assert serves both R2 and R4.                                                         R2, R4
     Then by owner: not T's, append it to fills; T's in CancelResting, append it to
     cancelled; T's in CancelAggressor, set aggrCancelled and break BEFORE touching fills,
     cancelled or i. aggrCancelled needs no invariant (R1's probe).                             R1
  4. After the loop rest := asks[i..]. The SumQ ensures needs the sum split at i: call the
     GIVEN SumQAppend on the two slices asks[..i] and asks[i..], as in W1.                     W1
     No step for the other ensures: CrossEnd follows from the invariants and the negated
     guard (or the break state); "nothing left crosses L" follows from AskSorted.          M184 R2
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the bound invariant:
  "index out of range" in the second invariant, "upper bound below lower bound or above length
  of sequence" in the three invariants that slice asks[..i], and "lower bound out of range" at
  rest := asks[i..]. Without the lengths invariant: three errors "a postcondition could not be
  proved on this return path" on the CancelResting CrossEnd ensures, each with a related
  location in CrossEnd's body (its bound, its forall, its last clause). Without the R2 step in
  the body: "this invariant could not be proved to be maintained by the loop" on the multiset
  and the SumQ invariants. Without the SumQAppend call, or without the W1 extensionality step:
  the postcondition error on the SumQ ensures. Without the guarded invariant: the postcondition
  error on the two CancelAggressor ensures `cancelled == [] && …` and
  `fills == asks[..|fills|] && …`. Appending T's order to cancelled before the break: the
  postcondition error on `cancelled == [] && …` and on the SumQ ensures (asks = [one order of
  T's at px <= L]: it ends up in cancelled and in rest). Guard asks[i].px < L: the
  postcondition error on both CrossEnd ensures, at CrossEnd's last clause (an ask priced
  exactly L is left unfilled).
*/

// BEGIN SPEC
datatype Order = Order(id: nat, owner: nat, px: int, qty: nat, ts: nat)

datatype STP = CancelResting | CancelAggressor

predicate AskBefore(a: Order, b: Order) {
  a.px < b.px || (a.px == b.px && a.ts < b.ts)
}

predicate AskSorted(s: seq<Order>) {
  forall i, j :: 0 <= i < j < |s| ==> AskBefore(s[i], s[j])
}

function SumQ(s: seq<Order>): nat {
  if |s| == 0 then 0 else SumQ(s[..|s| - 1]) + s[|s| - 1].qty
}

predicate CrossEnd(asks: seq<Order>, L: int, k: int) {
  0 <= k <= |asks| && (forall i :: 0 <= i < k ==> asks[i].px <= L) && (k < |asks| ==> asks[k].px > L)
}

method Sweep(asks: seq<Order>, T: nat, L: int, mode: STP)
  returns (fills: seq<Order>, cancelled: seq<Order>, rest: seq<Order>, aggrCancelled: bool)
  requires AskSorted(asks)
  ensures forall k :: 0 <= k < |fills| ==> fills[k].owner != T && fills[k].px <= L
  ensures SumQ(asks) == SumQ(fills) + SumQ(cancelled) + SumQ(rest)
  ensures mode == CancelResting ==> !aggrCancelled
  ensures mode == CancelResting ==> CrossEnd(asks, L, |fills| + |cancelled|)
  ensures mode == CancelResting ==> rest == asks[|fills| + |cancelled|..]
  ensures mode == CancelResting ==> multiset(fills) + multiset(cancelled) == multiset(asks[..|fills| + |cancelled|])
  ensures mode == CancelResting ==> forall k :: 0 <= k < |cancelled| ==> cancelled[k].owner == T
  ensures mode == CancelResting ==> forall k :: 0 <= k < |rest| ==> rest[k].px > L
  ensures mode == CancelAggressor ==> cancelled == [] && |fills| <= |asks|
  ensures mode == CancelAggressor ==> fills == asks[..|fills|] && rest == asks[|fills|..]
  ensures mode == CancelAggressor && aggrCancelled ==> |fills| < |asks| && asks[|fills|].px <= L && asks[|fills|].owner == T
  ensures mode == CancelAggressor && !aggrCancelled ==> CrossEnd(asks, L, |fills|)
// END SPEC
{
  fills, cancelled, aggrCancelled := [], [], false;
  var i := 0;
  while i < |asks| && asks[i].px <= L
    invariant i <= |asks|
    invariant forall k :: 0 <= k < i ==> asks[k].px <= L
    invariant forall k :: 0 <= k < |fills| ==> fills[k].owner != T && fills[k].px <= L
    invariant forall k :: 0 <= k < |cancelled| ==> cancelled[k].owner == T
    invariant |fills| + |cancelled| == i
    invariant multiset(fills) + multiset(cancelled) == multiset(asks[..i])
    invariant SumQ(fills) + SumQ(cancelled) == SumQ(asks[..i])
    invariant mode == CancelAggressor ==> cancelled == [] && fills == asks[..i]
  {
    assert asks[..i + 1] == asks[..i] + [asks[i]];
    if asks[i].owner == T {
      if mode == CancelAggressor {
        // WHY: break before anything changes: the state at the break is the one the
        // CancelAggressor ensures describe (fills == asks[..i], asks[i] is T's order).
        aggrCancelled := true;
        break;
      }
      cancelled := cancelled + [asks[i]];
    } else {
      fills := fills + [asks[i]];
    }
    i := i + 1;
  }
  rest := asks[i..];
  SumQAppend(asks[..i], asks[i..]);
  assert asks == asks[..i] + asks[i..];
}

// GIVEN (already proved; M001's SumConcat proof, mirrored for a sum that peels the LAST element).
// You call it; you do not change it.
lemma SumQAppend(a: seq<Order>, b: seq<Order>)
  ensures SumQ(a + b) == SumQ(a) + SumQ(b)
  decreases |b|
{
  if |b| == 0 {
    assert a + b == a;
  } else {
    assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];
    SumQAppend(a, b[..|b| - 1]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One scan loop over the crossing prefix (M184's R4 scan), splitting it by owner into fills
    and cancelled (R2), with a break for CancelAggressor (R1). The SumQ ensures needs the GIVEN
    SumQAppend at the end, used at the split point i as in W1.
H2. Invariants: the bound, "every ask passed is <= L", the two owner facts, then R2's multiset,
    R3's lengths, R4's running SumQ, and R5's guarded "aggressor mode: cancelled == [] and fills
    is asks[..i]". The body starts with the extensionality step for asks[..i + 1].
H3. The invariants that carry the bookkeeping:
      invariant |fills| + |cancelled| == i
      invariant multiset(fills) + multiset(cancelled) == multiset(asks[..i])
      invariant SumQ(fills) + SumQ(cancelled) == SumQ(asks[..i])
      invariant mode == CancelAggressor ==> cancelled == [] && fills == asks[..i]
    Body step: assert asks[..i + 1] == asks[..i] + [asks[i]];
    After the loop: rest := asks[i..]; SumQAppend(asks[..i], asks[i..]); assert asks == asks[..i] + asks[i..];
*/
