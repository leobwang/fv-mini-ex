// M189 | Iceberg refill loses priority | 15-20 min | datatypes, datatype update, snoc-defined sums, cons lemma, induction false, seq rotation, iceberg orders, trading systems
// GOAL
//   One price level of a limit order book: a queue seq<Iceberg>, front first. Time priority: the
//   front order trades first. An iceberg order shows only part of its size to the market.
//   Iceberg(id, shown, hidden, peak, ts): shown is the displayed quantity in lots, hidden the
//   reserve nobody sees, peak the display size it refills to, ts its priority timestamp.
//   WF(o) (well formed): 0 < shown <= peak. Depth(s) is what the market-data feed shows at the
//   level, the sum of shown; Total(s) is what can really trade, the sum of shown + hidden. Both
//   are snoc-defined: they peel off the LAST order. TimeOrder(s): ts increases front to back.
//   1. Prove SumsCons(x, s): Depth and Total of [x] + s, with the FRONT order peeled off. It
//      carries {:induction false}: Dafny's automatic induction would make the recursive call for
//      you; here you write it.
//   2. Write FillHead(lvl, q, clock): an incoming order of q lots (0 < q <= the front's shown)
//      trades with the front order h. If q < h.shown, h stays in front with shown - q. If h is
//      used up and has no hidden lots, it leaves the level. If h is used up and has hidden lots,
//      it is refilled: Min(peak, hidden) lots move from hidden to shown, ts becomes clock (later
//      than every ts in the level), and h goes to the BACK of the queue. A refill is a new
//      display, so it loses time priority (the rule of most exchanges). Total drops by exactly q;
//      Depth never shows more than one peak of new lots: the hidden reserve stays hidden.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes;
//   R5 and R6 need no step, so they have probes only).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the method below each have a SKELETON: the order in which those entries are used.

/* SKELETON · SumsCons
  1. Induct on s from the back, the way Depth and Total are defined. If |s| == 0 there is
     nothing to write: [x] + s has one order, and both sums unfold by themselves (no step).      R1
  2. Otherwise call SumsCons(x, s[..|s| - 1]): the induction hypothesis for s without its last
     order.                                                                                       R1
  3. Then make Depth([x] + s) and Total([x] + s) unfold one order at the back. Their last order
     is s's last; the verifier must also see that the rest, ([x] + s) without its last order,
     is [x] + s[..|s| - 1]: one extensionality assert.                                            R2
  Checkpoints (try each on a copy with tools/check-file <copy>). The empty body: two errors, "a
  postcondition could not be proved on this return path", one per ensures (Depth, then Total).
  Steps 1-3 without the step-2 call, or without the step-3 assert: the same two errors.
*/

// BEGIN SPEC
datatype Iceberg = Iceberg(id: nat, shown: nat, hidden: nat, peak: nat, ts: nat)

predicate WF(o: Iceberg) { 0 < o.shown <= o.peak }

function Min(a: nat, b: nat): nat { if a <= b then a else b }

function Depth(s: seq<Iceberg>): nat {
  if |s| == 0 then 0 else Depth(s[..|s| - 1]) + s[|s| - 1].shown
}

function Total(s: seq<Iceberg>): nat {
  if |s| == 0 then 0 else Total(s[..|s| - 1]) + s[|s| - 1].shown + s[|s| - 1].hidden
}

predicate TimeOrder(s: seq<Iceberg>) {
  forall i, j :: 0 <= i < j < |s| ==> s[i].ts < s[j].ts
}

lemma {:induction false} SumsCons(x: Iceberg, s: seq<Iceberg>)
  ensures Depth([x] + s) == x.shown + Depth(s)
  ensures Total([x] + s) == x.shown + x.hidden + Total(s)
// END SPEC
{
  if |s| > 0 {
    SumsCons(x, s[..|s| - 1]);
    // WHY: Depth/Total peel off the last order; the verifier must see what is left of [x] + s.
    assert ([x] + s)[..|s|] == [x] + s[..|s| - 1];
  }
}

/* SKELETON · FillHead
  1. Name the front, h := lvl[0], and write lvl as [h] followed by lvl[1..]: one extensionality
     assert, so that Depth(lvl) and Total(lvl) have SumsCons's [x] + s form.                     R3
  2. Call SumsCons(h, lvl[1..]): now both sums of lvl are known in terms of lvl[1..].             R4
  3. Three cases, in the order of the three per-case ensures:
       q < h.shown: r := [the front with shown - q] + lvl[1..]. Write the new front as an
         update of h that names only shown. Its sums need SumsCons once more, at the new
         front.                                                                                R5, R4
       q == h.shown and h.hidden == 0: r := lvl[1..]. No step.
       q == h.shown and h.hidden > 0: r := lvl[1..] + [the refilled order], with the fields of
         the third ensures (same id and peak, Min(peak, hidden) shown, the rest hidden,
         ts == clock). Its sums unfold at the back by themselves: no step.                       R6
  4. WF, ts <= clock and TimeOrder(r) need no step in any case: every pair of r is a pair of
     lvl, or ends at the refilled order, whose ts (clock) is later than every other.             W2
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the step-1 assert, or
  without the step-2 call: two errors, "a postcondition could not be proved on this return
  path", on the Total ensures and the Depth ensures. Without the second SumsCons call in the
  first case: the same two errors. Refilling in place (r := [the refilled order, old ts] +
  lvl[1..], with its own SumsCons call as in the first case): one postcondition error, on the
  third per-case ensures (its r == lvl[1..] + … line). Refilling to the back but
  keeping the old ts: that error, and one on TimeOrder(r) with a related location in
  TimeOrder's body (with two orders at ts 1 and 2, the refilled ts 1 ends up behind ts 2).
  Refilling a full peak (shown := h.peak, hidden := h.hidden - h.peak): rejected, "value does
  not satisfy the subset constraints of 'nat'", at the subtraction (e.g. hidden 3, peak 10 would
  leave hidden at -7). Refilling with another id (h.id + 1): no postcondition error; the run
  ends only when the verifier gives up, measured after about 30 s with "Verification of
  'FillHead' timed out after 30 seconds" (on another machine it may instead run out of
  resource). Compare each field of the refilled order with the third per-case ensures.
*/

// BEGIN SPEC
method FillHead(lvl: seq<Iceberg>, q: nat, clock: nat) returns (r: seq<Iceberg>)
  requires |lvl| > 0 && 0 < q <= lvl[0].shown
  requires forall k :: 0 <= k < |lvl| ==> WF(lvl[k]) && lvl[k].ts < clock
  requires TimeOrder(lvl)
  ensures Total(r) == Total(lvl) - q
  ensures Depth(r) <= Depth(lvl) - q + lvl[0].peak
  ensures forall k :: 0 <= k < |r| ==> WF(r[k]) && r[k].ts <= clock
  ensures TimeOrder(r)
  ensures q < lvl[0].shown ==> r == [lvl[0].(shown := lvl[0].shown - q)] + lvl[1..]
  ensures (q == lvl[0].shown && lvl[0].hidden == 0) ==> r == lvl[1..]
  ensures (q == lvl[0].shown && lvl[0].hidden > 0) ==>
    (var m := Min(lvl[0].peak, lvl[0].hidden);
     r == lvl[1..] + [Iceberg(lvl[0].id, m, lvl[0].hidden - m, lvl[0].peak, clock)])
// END SPEC
{
  var h := lvl[0];
  assert lvl == [h] + lvl[1..];
  SumsCons(h, lvl[1..]);
  if q < h.shown {
    var h2 := h.(shown := h.shown - q);
    r := [h2] + lvl[1..];
    SumsCons(h2, lvl[1..]);
  } else if h.hidden == 0 {
    r := lvl[1..];
  } else {
    // WHY: the refilled display is a new order for priority: newest ts, back of the queue.
    var m := Min(h.peak, h.hidden);
    r := lvl[1..] + [Iceberg(h.id, m, h.hidden - m, h.peak, clock)];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. SumsCons is the R1 + R2 pattern of the guide's append lemma, with [x] for s and s for t.
    FillHead is W1 (the front stays) and W2 (the front goes to the back) on icebergs: split lvl
    at its front (R3) and call SumsCons (R4).
H2. In SumsCons: when |s| > 0, the recursive call at s[..|s| - 1], then the extensionality
    assert that ([x] + s)[..|s|] is [x] + s[..|s| - 1]. In FillHead: the split and the call
    before the case split serve all three cases; only the first case calls SumsCons again.
H3. SumsCons: H2's two lines go inside `if |s| > 0 { … }`; the empty case has no code.
    FillHead:  var h := lvl[0]; assert lvl == [h] + lvl[1..]; SumsCons(h, lvl[1..]);
               then if q < h.shown { the R5 update h2 of h; r := [h2] + lvl[1..]; one more
               SumsCons call } else if h.hidden == 0 { r := lvl[1..]; } else { … }
*/
