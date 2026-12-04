// M195 | Order throttle and kill switch | 15-20 min | datatypes, match, counting spec function, induction lemma, existential latch, floor division, loop invariants, trading systems
// GOAL
//   An exchange gateway checks each request from one trading firm before it reaches the matching
//   engine. A request is NewOrder(t) (a new order sent at cycle t), Kill(t) (the firm's risk
//   officer hits the kill switch) or Reset(t) (the switch is released). Times are integer cycle
//   counters and never decrease along the stream (Mono). The gateway enforces a fixed subset of
//   two rules. The throttle: at most K = 4 accepted orders in each fixed window of W = 100 cycles,
//   where t lies in window t / W (cycles 0..99 are window 0, 100..199 window 1). The kill switch is
//   a latch: once a Kill arrives, every NewOrder is rejected until a Reset. Killed(rs, i) says the
//   latch is set just before request i: some earlier request is a Kill with no Reset after it.
//   Write Gate(rs). ok[i] says whether request i was accepted, acc lists the accepted orders' times
//   in arrival order (acc == Accepted(rs, ok)), and CountWin(acc, w) counts the entries of acc in
//   window w. Only NewOrders are accepted, never while Killed, and never more than K in a window.
//   A NewOrder is rejected only for a reason: the latch is set, or its window holds K accepted
//   orders. Accepted, CountWin and Killed are ghost, so the code keeps its own counter. First
//   prove CountWinFresh: a window later than every entry's window is empty. It carries
//   {:induction false}, which stops Dafny from proving it alone by automatic induction.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const W: nat := 100
const K: nat := 4

datatype Req = NewOrder(t: nat) | Kill(t: nat) | Reset(t: nat)

predicate Mono(rs: seq<Req>) {
  forall i, j :: 0 <= i < j < |rs| ==> rs[i].t <= rs[j].t
}

ghost function Accepted(rs: seq<Req>, ok: seq<bool>): seq<nat>
  requires |ok| == |rs|
{
  if |rs| == 0 then []
  else Accepted(rs[..|rs| - 1], ok[..|rs| - 1]) + (if ok[|rs| - 1] then [rs[|rs| - 1].t] else [])
}

ghost function CountWin(a: seq<nat>, w: nat): nat {
  if |a| == 0 then 0
  else CountWin(a[..|a| - 1], w) + (if a[|a| - 1] / W == w then 1 else 0)
}

ghost predicate Killed(rs: seq<Req>, i: nat)
  requires i <= |rs|
{
  exists j :: 0 <= j < i && rs[j].Kill? && (forall m :: j < m < i ==> !rs[m].Reset?)
}
// END SPEC

/* SKELETON · CountWinFresh
  1. Induction on a, peeling off the last entry as CountWin does: when |a| > 0, call the lemma
     on a[..|a| - 1]. Its requires needs no step: every entry of the prefix is an entry of a. R2
  2. The case |a| == 0 needs no step: CountWin of the empty sequence is 0 by its definition.
  Checkpoints (try each on a copy with tools/check-file <copy>). The empty body: "a
  postcondition could not be proved on this return path" on the ensures. The call on a[1..]
  instead: the same error, because CountWin peels off the LAST entry, not the first.
*/

// BEGIN SPEC
lemma {:induction false} CountWinFresh(a: seq<nat>, w: nat)
  requires forall k :: 0 <= k < |a| ==> a[k] / W < w
  ensures CountWin(a, w) == 0
// END SPEC
{
  if |a| > 0 {
    CountWinFresh(a[..|a| - 1], w);
  }
}

/* SKELETON · Gate
  1. State before the loop: acc and ok empty, a flag latched := false, the current window
     win: nat := 0 and cnt: nat := 0, the number of orders accepted in it. Give win and cnt
     their type: CountWin takes a nat.
  2. for i := 0 to |rs| with these invariants, in this order:
       the outputs so far:            |ok| == i,  acc == Accepted(rs[..i], ok)              R1
       the flag is the latch:         latched <==> Killed(rs, i)                            R3
       the counter:                   cnt == CountWin(acc, win)                             R4
       the cap, every window:         forall w :: …   (the third ensures, unchanged)        R4
       accepted times are not later:  forall k :: 0 <= k < |acc| ==> acc[k] / W <= win     R5
       the next request is not earlier:  i < |rs| ==> win <= …                              R5
       the two per-request ensures with |rs| replaced by i: forall k :: 0 <= k < i ==> …
  3. First in the body, the R1 step for rs at i, so Accepted(rs[..i + 1], …) unfolds.     R1
  4. Roll the window: if rs[i].t / W differs from win, call CountWinFresh on acc and the new
     window BEFORE setting win to it and cnt to 0.                                         R2, W1
  5. match rs[i] with all three cases. Kill sets latched, Reset clears it, and both append
     false to ok. The latch invariant then needs no step (R3's probes). A NewOrder(t) is
     accepted exactly when the latch is clear and cnt < K: append t to acc, add 1 to cnt,
     append true to ok. Before appending, the R1 step for acc + [t] keeps the proof fast.   R1, R4
  6. After the loop, the R1 step for rs[..|rs|] gives acc == Accepted(rs, ok).             R1
  The window-bound invariant needs no step: Mono gives rs[i].t <= rs[i + 1].t and floor
  division by W is monotone by itself (R5). No step either for the per-request invariants.
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the step of
  step 3: "this invariant could not be proved to be maintained by the loop" on
  acc == Accepted(rs[..i], ok). Without the lemma call of step 4: the same error on
  cnt == CountWin(acc, win). Without the second R5 invariant: "a precondition for this call
  could not be proved" at the CountWinFresh call (win == 0 for an empty acc is fine, but a
  later window may lie behind win). Without step 6: "a postcondition could not be proved on
  this return path" on acc == Accepted(rs, ok). `var win := 0;`: "value does not satisfy
  the subset constraints of 'nat'" at CountWin(acc, win).
*/

// BEGIN SPEC
method Gate(rs: seq<Req>) returns (acc: seq<nat>, ok: seq<bool>)
  requires Mono(rs)
  ensures |ok| == |rs|
  ensures acc == Accepted(rs, ok)
  ensures forall w :: CountWin(acc, w) <= K
  ensures forall i :: 0 <= i < |rs| ==> (ok[i] ==> rs[i].NewOrder? && !Killed(rs, i))
  ensures forall i :: 0 <= i < |rs| ==>
            (rs[i].NewOrder? && !ok[i] ==> (Killed(rs, i) || CountWin(acc, rs[i].t / W) == K))
// END SPEC
{
  acc := [];
  ok := [];
  var latched := false;
  var win: nat := 0;
  var cnt: nat := 0;
  for i := 0 to |rs|
    invariant |ok| == i
    invariant acc == Accepted(rs[..i], ok)
    invariant latched <==> Killed(rs, i)
    invariant cnt == CountWin(acc, win)
    invariant forall w :: CountWin(acc, w) <= K
    invariant forall k :: 0 <= k < |acc| ==> acc[k] / W <= win
    invariant i < |rs| ==> win <= rs[i].t / W
    invariant forall k :: 0 <= k < i ==> (ok[k] ==> rs[k].NewOrder? && !Killed(rs, k))
    invariant forall k :: 0 <= k < i ==>
                (rs[k].NewOrder? && !ok[k] ==> (Killed(rs, k) || CountWin(acc, rs[k].t / W) == K))
  {
    assert rs[..i + 1][..i] == rs[..i];
    if rs[i].t / W != win {
      // WHY: the new window is later than every accepted time, so it is still empty.
      CountWinFresh(acc, rs[i].t / W);
      win := rs[i].t / W;
      cnt := 0;
    }
    match rs[i] {
      case Kill(_) =>
        latched := true;
        ok := ok + [false];
      case Reset(_) =>
        latched := false;
        ok := ok + [false];
      case NewOrder(t) =>
        if !latched && cnt < K {
          // WHY: not needed for correctness, but without it the solver may search for minutes.
          assert (acc + [t])[..|acc|] == acc;
          acc := acc + [t];
          cnt := cnt + 1;
          ok := ok + [true];
        } else {
          ok := ok + [false];
        }
    }
  }
  assert rs[..|rs|] == rs;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. CountWinFresh is R2's induction on a's prefix. Gate is one pass over rs that keeps three
    pieces of state: the latch flag (R3), the current window and its counter (R4, W1).
H2. Roll the window before you look at the request: when rs[i].t / W is not win, the new
    window is still empty, by CountWinFresh (its premise is the R5 invariants). Then match.
    The outputs follow Accepted's last-element shape; unfold it with the R1 step.
H3. CountWinFresh: if |a| > 0 { CountWinFresh(a[..|a| - 1], w); }
    Gate's invariants:
      invariant |ok| == i
      invariant acc == Accepted(rs[..i], ok)
      invariant latched <==> Killed(rs, i)
      invariant cnt == CountWin(acc, win)
      invariant forall w :: CountWin(acc, w) <= K
      invariant forall k :: 0 <= k < |acc| ==> acc[k] / W <= win
      invariant i < |rs| ==> win <= rs[i].t / W
    plus the last two ensures with |rs| replaced by i.
*/
