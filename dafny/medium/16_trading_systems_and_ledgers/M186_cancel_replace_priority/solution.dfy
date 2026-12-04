// M186 | Cancel/replace priority rules | 15-20 min | datatypes, find loop, recursive filter, append lemma, induction false, slices, trading systems
// GOAL
//   One bid (buy) side of a limit order book, as in M184. An Order has an id, an owner (account
//   index), a limit price px in integer ticks, a quantity qty in integer lots and a priority
//   timestamp ts (the exchange's arrival sequence number). Before(a, b): a has priority over b,
//   a higher price first and at equal price the earlier ts first. BidSorted(s): every entry is
//   Before every later one. UniqueIds(s): no id occurs twice; Ids(s) is the set of ids in s.
//   A cancel/replace (an "amend"; in FIX, the message protocol between brokers and exchanges,
//   it is the OrderCancelReplaceRequest) changes the price or size of a resting order (one
//   already in the book, waiting to trade). The exchange rule is KeepsPriority: an order that
//   keeps its price and does not grow keeps its place in the queue; a price change or a size
//   increase loses it, exactly as if the order were cancelled and sent again. Without(s, id) is
//   s with the order id taken out.
//   Write Amend(s, id, newPx, newQty, now) for the order with this id, where now is later than
//   every ts in s and newQty is positive (an amend to 0 is a cancel). It returns the new side r
//   and the index j of the amended order in r:
//     keeps priority:  the same index and ts, qty := newQty;
//     loses priority:  px := newPx, qty := newQty, ts := now, and it joins the BACK of the queue
//                      at its new price (every order behind it bids lower);
//     either way:      r is sorted, has the same length as s, and Without(r, id) ==
//                      Without(s, id): every other order is unchanged and in the same order.
//   First prove WithoutAppend: Without distributes over +. It carries {:induction false}, which
//   turns off Dafny's automatic induction, so the proof must call itself on a shorter sequence.
//   Given, proved: the method Insert (M184's bid-side insert) and the lemmas CutSorted and
//   KeepSorted (cutting one order out, or replacing it by one with the same px and ts, keeps a
//   side sorted). Amend calls all three.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the method below each have a SKELETON: the order in which those entries are used.

/* SKELETON · WithoutAppend
  1. Induction on a, from the front: Without peels off a's FIRST element, so the smaller case
     is a[1..]. Split with if |a| == 0 { … } else { … }.                                    R2
  2. Base case: a + b is b, but the verifier does not see it by itself (one step).            R3
  3. Other case: Without(a + b, id) unfolds one element only after the step saying that
     (a + b)[1..] is a[1..] + b. Then the recursive call on a[1..] supplies the rest.        R1, R2
     W1 is the same shape for another statement.                                              W1
  Checkpoints (try each on a copy with tools/check-file <copy>). Each one gives one error,
  "a postcondition could not be proved on this return path", with the related location on the
  ensures. Without the R3 step: at the `if`. Without the R1 step, or without the recursive
  call: at the `else`.
*/

// BEGIN SPEC
datatype Order = Order(id: nat, owner: nat, px: int, qty: nat, ts: nat)

predicate Before(a: Order, b: Order) {
  a.px > b.px || (a.px == b.px && a.ts < b.ts)
}

predicate BidSorted(s: seq<Order>) {
  forall i, j :: 0 <= i < j < |s| ==> Before(s[i], s[j])
}

predicate UniqueIds(s: seq<Order>) {
  forall i, j :: 0 <= i < j < |s| ==> s[i].id != s[j].id
}

function Ids(s: seq<Order>): set<nat> {
  set k | 0 <= k < |s| :: s[k].id
}

// s with every order whose id is `id` taken out; the others keep their order.
function Without(s: seq<Order>, id: nat): seq<Order> {
  if |s| == 0 then [] else (if s[0].id == id then [] else [s[0]]) + Without(s[1..], id)
}

// The exchange's rule: same price and no larger size keeps the queue position.
predicate KeepsPriority(o: Order, newPx: int, newQty: nat) {
  newPx == o.px && newQty <= o.qty
}

lemma {:induction false} WithoutAppend(a: seq<Order>, b: seq<Order>, id: nat)
  ensures Without(a + b, id) == Without(a, id) + Without(b, id)
// END SPEC
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[1..] == a[1..] + b;
    WithoutAppend(a[1..], b, id);
  }
}

// Taking out one order x with this id: the rest is the same as without it.
lemma WithoutSplice(a: seq<Order>, x: Order, b: seq<Order>, id: nat)
  requires x.id == id
  ensures Without(a + [x] + b, id) == Without(a + b, id)
{
  WithoutAppend(a + [x], b, id);
  WithoutAppend(a, [x], id);
  WithoutAppend(a, b, id);
}

// GIVEN (complete): two sortedness facts, each proved with no step. CutSorted: cutting one
// order out keeps a side sorted and every ts below now. KeepSorted: so does replacing one order
// by one with the same px and ts. Both facts are true inside Amend too, but there the verifier
// finds their proofs only on some runs (Traps); in a lemma the context holds nothing else.
lemma CutSorted(s: seq<Order>, i: nat, t: seq<Order>, now: nat)
  requires BidSorted(s) && i < |s| && t == s[..i] + s[i + 1..]
  requires forall k :: 0 <= k < |s| ==> s[k].ts < now
  ensures BidSorted(t)
  ensures forall k :: 0 <= k < |t| ==> t[k].ts < now
{
}

lemma KeepSorted(s: seq<Order>, i: nat, v: Order)
  requires BidSorted(s) && i < |s| && v.px == s[i].px && v.ts == s[i].ts
  ensures BidSorted(s[..i] + [v] + s[i + 1..])
{
}

// GIVEN (complete): M184's insert. The scan steps past every order priced at or above o
// (guard >=, equality kept: o is the newest, so it joins the back of its price level). A caller
// knows only the two ensures, never the body.
method Insert(t: seq<Order>, o: Order) returns (r: seq<Order>, j: nat)
  requires BidSorted(t)
  requires forall k :: 0 <= k < |t| ==> t[k].ts < o.ts
  ensures j <= |t| && r == t[..j] + [o] + t[j..]
  ensures BidSorted(r)
{
  j := 0;
  while j < |t| && t[j].px >= o.px
    invariant j <= |t|
    invariant forall k :: 0 <= k < j ==> t[k].px >= o.px
  {
    j := j + 1;
  }
  r := t[..j] + [o] + t[j..];
}

/* SKELETON · Amend
  1. Find i, the index of the order with this id: a loop `while s[i].id != id` from i := 0.
     It needs three annotations, the bound first:                                            R4
       i stays in range:                    i < |s|
       every order passed has another id:   forall k :: 0 <= k < i ==> …
       the loop's measure:                  decreases |s| - i
     After the loop s[i].id == id. UniqueIds(s) makes i the only such index: the last ensures
     uses that at every k, no step.
  2. A helper lemma of your own, WithoutSplice, after WithoutAppend (outside the spec
     regions): for x.id == id,
       Without(a + [x] + b, id) == Without(a + b, id)
     Its proof is three WithoutAppend calls. To find their arguments, rewrite both sides
     into Without of single pieces, one + at a time.                                          W2
  3. Write s as its three pieces around i (one step), then use WithoutSplice to take s[i]
     out of Without(s, id).                                                                   W2
  4. Keeps priority: v is s[i] with the new qty, r is s with v in place of s[i], j := i.
     Write r as a concatenation of three pieces, not as s[i := v] (Traps). One given lemma
     supplies BidSorted(r); your helper supplies the Without ensures.                     R5, W2
  5. Loses priority: o is s[i] with the new px and qty and ts := now; t is s with s[i] cut
     out. The given Insert(t, o) puts o back. Its two requires are the two ensures of one
     given lemma (o.ts is now): call that lemma just before. After the call you know only
     Insert's ensures (where o went, and BidSorted(r)). The Without ensures then needs a
     split of t at j and your helper. The "back of the queue" ensures needs no step: it
     follows from BidSorted(r) and ts := now.                                             R5, W2
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the bound invariant:
  "index out of range" in the second invariant. Without the second invariant: "this invariant
  could not be proved to be maintained by the loop", on i < |s|. Without the decreases:
  "cannot prove termination; try supplying a decreases clause for the loop". Without the
  step-3 split of s, or with r := s[i := v] in step 4: "a postcondition could not be proved on
  this return path", on the Without ensures. With Insert's first ensures cut to
  j <= |t| && |r| == |t| + 1 && r[j] == o (edit the given code on the copy): that error on
  the Without ensures and on the last ensures, since Amend no longer knows the other orders.
  Without both given-lemma calls Amend still verifies on this file, by luck; delete them and
  also write v inline in step 4 (s[i].(qty := newQty) in both remaining places), and the Insert
  call in the other branch fails: "a precondition for this call could not be proved", on
  requires BidSorted(t) (Traps).
*/

// BEGIN SPEC
method Amend(s: seq<Order>, id: nat, newPx: int, newQty: nat, now: nat) returns (r: seq<Order>, j: nat)
  requires BidSorted(s) && UniqueIds(s) && id in Ids(s)
  requires forall k :: 0 <= k < |s| ==> s[k].ts < now
  requires newQty > 0
  ensures BidSorted(r)
  ensures |r| == |s| && j < |r| && r[j].id == id
  ensures Without(r, id) == Without(s, id)
  ensures forall k :: 0 <= k < |s| && s[k].id == id ==>
            (if KeepsPriority(s[k], newPx, newQty)
             then j == k && r[j] == s[k].(qty := newQty)
             else r[j] == s[k].(px := newPx, qty := newQty, ts := now)
                  && forall m :: j < m < |r| ==> r[m].px < newPx)
// END SPEC
{
  var i := 0;
  while s[i].id != id
    invariant i < |s|
    invariant forall k :: 0 <= k < i ==> s[k].id != id
    decreases |s| - i
  {
    i := i + 1;
  }
  assert s == s[..i] + [s[i]] + s[i + 1..];
  WithoutSplice(s[..i], s[i], s[i + 1..], id);
  if KeepsPriority(s[i], newPx, newQty) {
    var v := s[i].(qty := newQty);
    KeepSorted(s, i, v);
    r, j := s[..i] + [v] + s[i + 1..], i;
    WithoutSplice(s[..i], v, s[i + 1..], id);
  } else {
    var o := s[i].(px := newPx, qty := newQty, ts := now);
    var t := s[..i] + s[i + 1..];
    CutSorted(s, i, t, now);  // WHY: Insert's two requires, proved outside Amend's large context
    r, j := Insert(t, o);
    assert t == t[..j] + t[j..];
    WithoutSplice(t[..j], o, t[j..], id);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. WithoutAppend is W1's proof shape: a base case, an unfolding step, a recursive call
    (R1–R3). Amend is three parts: find the order (R4), cut it out of s, put the amended order
    back (at i, or with the given Insert, R5); the given lemmas supply sortedness. Each Without
    fact comes from the helper lemma WithoutSplice built on WithoutAppend, applied after writing
    the sequence as the pieces it talks about (W2).
H2. The find loop needs i < |s|, "every passed order has another id" and decreases |s| - i.
    WithoutSplice(a, x, b, id): Without(a + [x] + b, id) == Without(a + b, id) when x.id == id,
    from WithoutAppend at (a + [x], b), (a, [x]) and (a, b). Split s around i, and t around j
    (after r, j := Insert(t, o)), before each WithoutSplice call. Call KeepSorted(s, i, v) in
    the keep branch and CutSorted(s, i, t, now) before the Insert call.
H3. WithoutAppend:  if |a| == 0 { assert a + b == b; }
                    else { assert (a + b)[1..] == a[1..] + b; WithoutAppend(a[1..], b, id); }
    Amend, after the find loop:
      assert s == s[..i] + [s[i]] + s[i + 1..];
      WithoutSplice(s[..i], s[i], s[i + 1..], id);
    keeps priority:  KeepSorted(s, i, v);  r, j := s[..i] + [v] + s[i + 1..], i;
                     WithoutSplice(s[..i], v, s[i + 1..], id);
    loses priority:  CutSorted(s, i, t, now);  r, j := Insert(t, o);  assert t == t[..j] + t[j..];
                     WithoutSplice(t[..j], o, t[j..], id);
*/
