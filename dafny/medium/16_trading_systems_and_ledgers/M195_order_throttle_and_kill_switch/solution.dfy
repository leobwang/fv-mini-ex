// M195 | Order throttle and kill switch | 15-20 min | datatypes, match, counting spec function, induction lemma, existential latch, floor division, sequence prefixes, loop invariants, trading systems
// GOAL
//   An exchange gateway checks each request from one trading firm before it reaches the matching
//   engine. A request is NewOrder(t) (a new order sent at cycle t), Kill(t) (the firm's risk
//   officer hits the kill switch) or Reset(t) (the switch is released). Times are integer cycle
//   counters and never decrease along the stream (Mono). The gateway applies two rules, a fixed
//   subset of real pre-trade controls. The throttle: at most K = 4 accepted orders in each fixed
//   window of W = 100 cycles, where cycle t lies in window t / W (cycles 0..99 are window 0,
//   100..199 window 1). The kill switch is a latch: once a Kill arrives, every NewOrder is
//   rejected until a Reset. Killed(rs, i) says the latch is set just before request i: some
//   earlier request is a Kill with no Reset after it. Write Gate(rs). ok[i] says whether request
//   i was accepted. Accepted(rs, ok) lists, in arrival order, the times rs[k].t of the requests
//   with ok[k] true; acc must be that list. CountWin(a, w) counts the entries of a in window w.
//   The last ensures fixes every answer: request i is accepted exactly when it is a NewOrder, the
//   latch is clear, and fewer than K orders were accepted in its window BEFORE it (counted on
//   Accepted(rs, ok[..i]), the answers before i). So no window ever holds more than K, and an
//   order is never turned away while its window still has room. Accepted, CountWin and Killed
//   are ghost, so the code keeps its own counter. First prove CountWinFresh: a window later than
//   every entry's window is empty. It carries {:induction false}, which stops Dafny from proving
//   it alone by automatic induction. Gate carries {:isolate_assertions}: the verifier checks each
//   invariant and ensures as its own query, because the whole loop in one query is too
//   expensive and its result depends on the solver's random seed.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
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
  requires |ok| <= |rs|
{
  if |ok| == 0 then []
  else Accepted(rs, ok[..|ok| - 1]) + (if ok[|ok| - 1] then [rs[|ok| - 1].t] else [])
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
     on a[..|a| - 1]. Its requires needs no step: every entry of the prefix is an entry of a.  R1
  2. The case |a| == 0 needs no step: CountWin of the empty sequence is 0 by its definition.
  Checkpoints (try each on a copy with tools/check-file <copy>). The empty body: "a
  postcondition could not be proved on this return path" on ensures CountWin(a, w) == 0. The
  call on a[1..] instead: the same error, because CountWin peels off the LAST entry, not the
  first.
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
     win: nat := 0 and cnt: nat := 0, the number of orders accepted in it. Write the type nat on
     win: CountWin takes a nat, and `var win := 0;` makes win an int.
  2. for i := 0 to |rs| with these invariants:
       the outputs so far:            |ok| == i,  acc == Accepted(rs, ok)                    R2
       the flag is the latch:         latched <==> Killed(rs, i)                             R4
       the counter of the window:     cnt == CountWin(acc, win)                              R5
       accepted times are not later:  forall k :: 0 <= k < |acc| ==> acc[k] / W <= win      R6
       the next request is not earlier:  i < |rs| ==> win <= …                               R6
       the last ensures with |rs| replaced by i:  forall k :: 0 <= k < i ==> …
  3. First in the body, roll the window: if rs[i].t / W differs from win, call CountWinFresh on
     acc and the new window BEFORE setting win to it and cnt to 0. The call's requires comes
     from the two R6 invariants, with no step.                                       R1, R6, W1
  4. match rs[i] with all three cases: Kill sets latched, Reset clears it, and a NewOrder is
     accepted exactly when the latch is clear and cnt < K (a local accept, false for the
     other two). The latch invariant needs no step (R4's probes).                           R4
  5. If accept: append rs[i].t to acc and add 1 to cnt. Then, right before appending accept to
     ok, assert that the append leaves every prefix ok[..k] with k <= i as it was. That one
     quantified assert is the only step the last invariant needs: the count before k, the latch
     and the counter (R5: cnt < K is CountWin(acc, win) < K) need no step.                  R3
  No step after the loop: the invariants at i = |rs| are the ensures.
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the CountWinFresh
  call: "this invariant could not be proved to be maintained by the loop" on
  cnt == CountWin(acc, win). Without either R6 invariant: "a precondition for this call could
  not be proved" at the CountWinFresh call (the loop then forgets where the accepted times and
  the next request lie relative to win: Mono compares requests, it never mentions win).
  Without the R3 assert, or with only its last instance (ok + [accept])[..i] == ok: the
  maintained error on the last invariant. The same error, on the same invariant, for the test
  cnt <= K (a fifth NewOrder at cycle 0 is accepted), for the counter invariant left out, and
  for accepting without !latched (Kill(0), NewOrder(1) accepts the order), though for that
  last one tools/check-file says "timed out" at the invariant (other solver seeds give the
  maintained error or "out of resource" there). `var win := 0;`:
  "value does not satisfy the subset constraints of 'nat'" at CountWin(acc, win) in the
  counter invariant.
*/

// BEGIN SPEC
method {:isolate_assertions} Gate(rs: seq<Req>) returns (acc: seq<nat>, ok: seq<bool>)
  requires Mono(rs)
  ensures |ok| == |rs|
  ensures acc == Accepted(rs, ok)
  ensures forall i :: 0 <= i < |rs| ==>
            ok[i] == (rs[i].NewOrder? && !Killed(rs, i) && CountWin(Accepted(rs, ok[..i]), rs[i].t / W) < K)
// END SPEC
{
  acc, ok := [], [];
  var latched := false;
  var win: nat := 0;
  var cnt: nat := 0;
  for i := 0 to |rs|
    invariant |ok| == i
    invariant acc == Accepted(rs, ok)
    invariant latched <==> Killed(rs, i)
    invariant cnt == CountWin(acc, win)
    invariant forall k :: 0 <= k < |acc| ==> acc[k] / W <= win
    invariant i < |rs| ==> win <= rs[i].t / W
    invariant forall k :: 0 <= k < i ==>
                ok[k] == (rs[k].NewOrder? && !Killed(rs, k) && CountWin(Accepted(rs, ok[..k]), rs[k].t / W) < K)
  {
    if rs[i].t / W != win {
      // WHY: the new window is later than every accepted time, so it is still empty.
      CountWinFresh(acc, rs[i].t / W);
      win, cnt := rs[i].t / W, 0;
    }
    var accept := false;
    match rs[i] {
      case Kill(_) =>
        latched := true;
      case Reset(_) =>
        latched := false;
      case NewOrder(_) =>
        accept := !latched && cnt < K;
    }
    if accept {
      acc, cnt := acc + [rs[i].t], cnt + 1;
    }
    // WHY: appending to ok leaves every earlier prefix ok[..k] as it was.
    assert forall k :: 0 <= k <= i ==> (ok + [accept])[..k] == ok[..k];
    ok := ok + [accept];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. CountWinFresh is R1's induction on a's prefix. Gate is one pass over rs that keeps three
    pieces of state: the latch flag (R4), and the current window with its counter (R5, R6, W1).
H2. Roll the window before you look at the request: when rs[i].t / W is not win, the new
    window is still empty, by CountWinFresh (its requires is the two R6 invariants). Then
    match on the request to set the latch and decide accept. The outputs follow Accepted's
    last-element shape (R2), and the last invariant looks at ok[..k], so before appending to ok
    say that no earlier prefix changes (R3).
H3. CountWinFresh: if |a| > 0 { CountWinFresh(a[..|a| - 1], w); }
    Gate's invariants:
      invariant |ok| == i
      invariant acc == Accepted(rs, ok)
      invariant latched <==> Killed(rs, i)
      invariant cnt == CountWin(acc, win)
      invariant forall k :: 0 <= k < |acc| ==> acc[k] / W <= win
      invariant i < |rs| ==> win <= rs[i].t / W
    plus the last ensures with |rs| replaced by i. Before ok := ok + [accept];
      assert forall k :: 0 <= k <= i ==> (ok + [accept])[..k] == ok[..k];
*/
