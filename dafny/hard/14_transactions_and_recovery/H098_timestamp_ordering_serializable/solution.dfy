// H098 | Basic timestamp ordering | 30-45 min | datatypes, maps, replay function, induction on a prefix, generalized induction, lemma calls, forall statement, proof by contradiction, set comprehension, timestamp ordering, conflict serializability, milestones
// GOAL
//   Basic timestamp ordering (TO), a concurrency-control scheduler that needs no locks: the order
//   of the transactions is fixed in advance by their timestamps. A history h is a seq of
//   operations, run one at a time in order (an operation's index is its time). An operation is
//   Read(t, k) or Write(t, k, v): transaction t reads or writes key k (t and k are nat ids; v is
//   the int written). Transaction t's timestamp is t itself, so timestamps are distinct.
//   Conflict and PrecEdges are as in M161: two operations CONFLICT when they are of different
//   transactions, on the same key, and at least one is a Write; PrecEdges(h) is the precedence
//   graph, an edge (h[i].t, h[j].t) for each conflicting pair at positions i < j.
//   The scheduler's state Sched keeps two maps from keys to timestamps: rts[k], the largest
//   timestamp that has read k, and wts[k], the timestamp of the last write of k. A key absent
//   from rts has no reader yet; absent from wts, no writer yet. Admits(s, op) is the TO test:
//   Read(t, k) is admitted iff k has no writer or wts[k] <= t; Write(t, k, v) iff (k has no
//   reader or rts[k] <= t) and (k has no writer or wts[k] <= t). (The Thomas write rule, which
//   skips a late write instead of rejecting it, is not used.) Step(s, op) is the state after an
//   admitted op: a Read sets rts[k] to the larger of rts[k] and t (to t if k had no reader); a
//   Write sets wts[k] := t. Run(h) replays h from empty maps. Accepted(h): every operation is
//   admitted in the state replayed from the operations before it, Admits(Run(h[..n]), h[n]).
//   Cycle(E, c): the walk c[0] -> c[1] -> ... along edges of E returns to c[0] (|c| >= 2).
//   h is CONFLICT-SERIALIZABLE when swapping adjacent non-conflicting operations of different
//   transactions can turn it into a serial history (the transactions one after another); this
//   holds exactly when its precedence graph has no cycle (M161, H096).
//   Prove TOSerializable: in an accepted history every conflicting pair runs in timestamp order
//   (the earlier operation has the smaller t), and so the precedence graph has no cycle: h is
//   conflict-serializable, in timestamp order. The cycle half is yours too: the milestone
//   RankedAcyclic says a graph whose edges all go up (e.0 < e.1) has no cycle.
//
// GUIDE
//   Entries R1–R8 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Op = Read(t: nat, k: nat) | Write(t: nat, k: nat, v: int)

predicate Conflict(a: Op, b: Op) {
  a.t != b.t && a.k == b.k && (a.Write? || b.Write?)
}

ghost function PrecEdges(h: seq<Op>): set<(nat, nat)> {
  set i, j | 0 <= i < j < |h| && Conflict(h[i], h[j]) :: (h[i].t, h[j].t)
}

datatype Sched = Sched(rts: map<nat, nat>, wts: map<nat, nat>)

predicate Admits(s: Sched, op: Op) {
  if op.Read? then op.k !in s.wts || s.wts[op.k] <= op.t
  else (op.k !in s.rts || s.rts[op.k] <= op.t) && (op.k !in s.wts || s.wts[op.k] <= op.t)
}

function Step(s: Sched, op: Op): Sched {
  if op.Read? then
    s.(rts := s.rts[op.k := if op.k in s.rts && s.rts[op.k] > op.t then s.rts[op.k] else op.t])
  else
    s.(wts := s.wts[op.k := op.t])
}

function Run(h: seq<Op>): Sched {
  if |h| == 0 then Sched(map[], map[]) else Step(Run(h[..|h| - 1]), h[|h| - 1])
}

predicate Accepted(h: seq<Op>) {
  forall n :: 0 <= n < |h| ==> Admits(Run(h[..n]), h[n])
}

ghost predicate Cycle(E: set<(nat, nat)>, c: seq<nat>) {
  |c| >= 2 && c[0] == c[|c| - 1] && forall m :: 0 <= m < |c| - 1 ==> (c[m], c[m + 1]) in E
}
// END SPEC

/* SKELETON · TOSerializable
  Prove the milestones first; they sit after this lemma, in this order. ./check accepts your own
  declarations after END SPEC, so you may change the milestones or add helpers (step 4 needs one).
  1. RtsBound(h, n): induction on n. For n > 0: the lemma at n - 1 (R2), and the step that unfolds
     Run(h[..n]) by one operation (R1). A Read takes the larger value, so rts never goes down:
     no Accepted needed.                                                                 R1, R2
  2. WtsBound(h, n): the same two steps. A Write overwrites wts[k], so this holds only because
     each Write was admitted: Accepted(h) is in the requires.                                R3
  3. EdgeIncreasing(h, i, j): the two bounds, at the state h[j] was tested in (R4). Admits at j
     then settles the W-R, R-W and W-W cases by itself, and Conflict's a.t != b.t makes the
     order strict: no case split.                                                            R4
  4. RankedAcyclic(E). A cycle closes (it ends where it starts) and a shorter piece of it does
     not, so the cycle statement cannot be its own induction hypothesis. Write a helper of your
     own after END SPEC that drops the closing: the value climbs strictly from c[0] along the
     walk, by induction (R7). Then a forall statement with `ensures false` over the cycles,
     whose body calls the helper once (R8).                                              R7, R8
  5. TOSerializable, first ensures: a forall statement over the conflicting pairs whose body
     calls EdgeIncreasing (R5). Second ensures: RankedAcyclic(PrecEdges(h)). Its requires (every
     edge goes up) needs no step after the forall: membership in PrecEdges names its two
     positions, so no `:|` is needed.                                                R5, R6, W1
  Checkpoints. Try a checkpoint on a copy: tools/check-file <copy>. In RtsBound or WtsBound,
  without the call at n - 1, or without the unfold step: "a postcondition could not be proved
  on this return path", on the `if n > 0` line, related location the ensures. WtsBound
  without Accepted(h) in its requires: the same error. In EdgeIncreasing, without either
  bound call, or with WtsBound at i or j + 1 instead of j: the same error, on the body's
  opening `{`. In your helper (stated for positions m of a cycle), without its call at m - 1:
  the same error, on its `if`. In RankedAcyclic, without the helper call: "possible violation
  of postcondition of forall statement", on the forall line. In TOSerializable, without the
  forall statement: one error, "a precondition for this call could not be proved" at the
  RankedAcyclic call, related location its requires (the first ensures is not reported: the
  failed requires is then assumed, and it implies it); without the RankedAcyclic call: "a
  postcondition could not be proved on this return path", related location the Cycle ensures.
*/

// BEGIN SPEC
lemma TOSerializable(h: seq<Op>)
  requires Accepted(h)
  ensures forall i, j :: 0 <= i < j < |h| && Conflict(h[i], h[j]) ==> h[i].t < h[j].t
  ensures forall c :: !Cycle(PrecEdges(h), c)
// END SPEC
{
  forall i, j | 0 <= i < j < |h| && Conflict(h[i], h[j]) ensures h[i].t < h[j].t {
    EdgeIncreasing(h, i, j);
  }
  // WHY: no `var i, j :|` for the edges: membership in PrecEdges gives its positions by itself.
  RankedAcyclic(PrecEdges(h));
}

// MILESTONE (optional: change or delete)
// After h[..n], every Read among the first n operations is covered by rts.
lemma RtsBound(h: seq<Op>, n: nat)
  requires n <= |h|
  ensures forall i :: 0 <= i < n && h[i].Read? ==>
            h[i].k in Run(h[..n]).rts && Run(h[..n]).rts[h[i].k] >= h[i].t
{
  if n > 0 {
    RtsBound(h, n - 1);
    assert h[..n][..n - 1] == h[..n - 1];
  }
}

// MILESTONE (optional: change or delete)
// After h[..n], every Write among the first n operations is covered by wts.
lemma WtsBound(h: seq<Op>, n: nat)
  requires Accepted(h) && n <= |h|
  ensures forall i :: 0 <= i < n && h[i].Write? ==>
            h[i].k in Run(h[..n]).wts && Run(h[..n]).wts[h[i].k] >= h[i].t
{
  if n > 0 {
    WtsBound(h, n - 1);
    // WHY: Run peels off the last operation, so Run(h[..n]) unfolds only once h[..n] minus its
    // last element is seen to be h[..n - 1].
    assert h[..n][..n - 1] == h[..n - 1];
  }
}

// MILESTONE (optional: change or delete)
// A conflicting pair i < j of an accepted history runs in timestamp order.
lemma EdgeIncreasing(h: seq<Op>, i: nat, j: nat)
  requires Accepted(h) && i < j < |h| && Conflict(h[i], h[j])
  ensures h[i].t < h[j].t
{
  WtsBound(h, j);
  RtsBound(h, j);
}

// MILESTONE (optional: change or delete)
// If every edge of E goes up, no walk along E returns to its start.
lemma RankedAcyclic(E: set<(nat, nat)>)
  requires forall e :: e in E ==> e.0 < e.1
  ensures forall c :: !Cycle(E, c)
{
  forall c | Cycle(E, c) ensures false {
    Climb(E, c, |c| - 1);
  }
}

// The helper RankedAcyclic needs: c[0] is below every later position of a cycle.
// WHY: stated for every position m, not for the cycle's end, so the call at m - 1 applies.
lemma Climb(E: set<(nat, nat)>, c: seq<nat>, m: nat)
  requires forall e :: e in E ==> e.0 < e.1
  requires Cycle(E, c) && 1 <= m < |c|
  ensures c[0] < c[m]
{
  if m > 1 {
    Climb(E, c, m - 1);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything comes from what the replayed state before position j says about the operations
    before j: every earlier Write of k has t <= wts[k], every earlier Read of k has t <= rts[k]
    (the milestones RtsBound, WtsBound). Admits at j compares those with h[j].t (R4). For the
    graph: along a cycle whose edges all go up the value would climb all the way round, and
    yet it ends at c[0].
H2. Both bounds by induction on n: the lemma at n - 1 (R2) plus the unfold step (R1). WtsBound
    needs Accepted (R3): a Write overwrites wts[k], and only its admission test keeps the new
    value at least the old. EdgeIncreasing calls both bounds at j. RankedAcyclic: a helper
    "c[0] < c[m] for every position 1 <= m < |c| of a cycle", by induction on m (R7), then
    `forall c | Cycle(E, c) ensures false` calling it at the last position (R8).
    TOSerializable: a forall statement over EdgeIncreasing (R5), then RankedAcyclic (R6, W1).
H3. Each bound:  if n > 0 { RtsBound(h, n - 1); assert h[..n][..n - 1] == h[..n - 1]; }
    The helper:  lemma Climb(E: set<(nat, nat)>, c: seq<nat>, m: nat)
                   requires forall e :: e in E ==> e.0 < e.1
                   requires Cycle(E, c) && 1 <= m < |c|
                   ensures c[0] < c[m]
                 { if m > 1 { Climb(E, c, m - 1); } }
    TOSerializable:  forall i, j | 0 <= i < j < |h| && Conflict(h[i], h[j])
                       ensures h[i].t < h[j].t { EdgeIncreasing(h, i, j); }
*/
