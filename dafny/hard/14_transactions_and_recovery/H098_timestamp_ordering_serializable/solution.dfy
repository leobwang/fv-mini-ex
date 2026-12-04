// H098 | Basic timestamp ordering | 40-60 min | datatypes, maps, replay function, induction on a prefix, sequence extensionality, lemma calls, forall statement, assign such that, exists witness, set comprehension, timestamp ordering, Thomas write rule, conflict serializability, milestones
// GOAL
//   Basic timestamp ordering (TO), a concurrency-control scheduler that needs no locks: the order
//   of the transactions is fixed in advance by their timestamps. An operation is Read(t, k) or
//   Write(t, k, v): transaction t reads or writes key k (t and k are nat ids; v is the int
//   written). Transaction t's timestamp is t itself, so timestamps are distinct. A history h is
//   the seq of operations the scheduler ADMITTED, in the order they ran (an operation's index is
//   its time). A rejected operation is not in h: its transaction would abort and restart under a
//   new timestamp, which is not modeled.
//   Conflict and PrecEdges are as in M161: two operations CONFLICT when they are of different
//   transactions, on the same key, and at least one is a Write; PrecEdges(h) is the precedence
//   graph, an edge (h[i].t, h[j].t) for each conflicting pair at positions i < j. Cycle(E, c):
//   the walk c[0] -> c[1] -> ... along edges of E returns to c[0] (|c| >= 2). A history is
//   CONFLICT-SERIALIZABLE (equivalent to running its transactions one after another) exactly
//   when its precedence graph has no cycle (M161, H096).
//   The scheduler's state Sched keeps two maps from keys to timestamps: rts[k], the largest
//   timestamp that has read k, and wts[k], the timestamp of the last write that took effect on
//   k. A key absent from rts has no reader yet; absent from wts, no writer yet. Admits(s, op) is
//   the TO test: Read(t, k) is admitted iff k has no writer or wts[k] <= t; Write(t, k, v) iff k
//   has no reader or rts[k] <= t. An admitted Write with wts[k] > t is OBSOLETE (a younger
//   transaction already wrote k): by the THOMAS WRITE RULE it is skipped and changes nothing.
//   Step(s, op) is the state after an admitted op: a Read sets rts[k] to the larger of rts[k]
//   and t (to t if k had no reader); an obsolete Write leaves s; any other Write sets wts[k] := t.
//   Run(h) replays h from empty maps. Accepted(h): every operation is admitted in the state
//   replayed from the operations before it, Admits(Run(h[..n]), h[n]). Eff(h), the effective
//   history, is h without its obsolete writes.
//   RankedAcyclic is given, proved: a graph whose edges all go up (e.0 < e.1) has no cycle.
//   Prove TOSerializable: the effective history of an accepted history is conflict-serializable.
//   Then prove RawCycle: h itself need not be, so the theorem needs Eff. Cycle and PrecEdges are
//   ghost: code cannot call them. ./check accepts your own declarations after END SPEC. The
//   milestones are optional.
//
// GUIDE
//   Entries R1–R8 and W1: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas below have a SKELETON each: the order in which those entries are used,
//   milestones included.

// BEGIN SPEC
datatype Op = Read(t: nat, k: nat) | Write(t: nat, k: nat, v: int)

predicate Conflict(a: Op, b: Op) {
  a.t != b.t && a.k == b.k && (a.Write? || b.Write?)
}

ghost function PrecEdges(h: seq<Op>): set<(nat, nat)> {
  set i, j | 0 <= i < j < |h| && Conflict(h[i], h[j]) :: (h[i].t, h[j].t)
}

datatype Sched = Sched(rts: map<nat, nat>, wts: map<nat, nat>)

// A Read is too late after a younger write; a Write is too late after a younger read.
predicate Admits(s: Sched, op: Op) {
  if op.Read? then op.k !in s.wts || s.wts[op.k] <= op.t
  else op.k !in s.rts || s.rts[op.k] <= op.t
}

// A Write older than the last write that took effect on its key (Thomas: skip it).
predicate Obsolete(s: Sched, op: Op) {
  op.Write? && op.k in s.wts && op.t < s.wts[op.k]
}

function Step(s: Sched, op: Op): Sched {
  if op.Read? then
    s.(rts := s.rts[op.k := if op.k in s.rts && s.rts[op.k] > op.t then s.rts[op.k] else op.t])
  else if Obsolete(s, op) then s
  else s.(wts := s.wts[op.k := op.t])
}

// The state h leaves, replayed from empty maps (peels off the LAST operation).
function Run(h: seq<Op>): Sched {
  if |h| == 0 then Sched(map[], map[]) else Step(Run(h[..|h| - 1]), h[|h| - 1])
}

predicate Accepted(h: seq<Op>) {
  forall n :: 0 <= n < |h| ==> Admits(Run(h[..n]), h[n])
}

// h without its obsolete writes (also peels off the LAST operation).
function Eff(h: seq<Op>): seq<Op> {
  if |h| == 0 then []
  else Eff(h[..|h| - 1]) + (if Obsolete(Run(h[..|h| - 1]), h[|h| - 1]) then [] else [h[|h| - 1]])
}

ghost predicate Cycle(E: set<(nat, nat)>, c: seq<nat>) {
  |c| >= 2 && c[0] == c[|c| - 1] && forall m :: 0 <= m < |c| - 1 ==> (c[m], c[m + 1]) in E
}

// Given, proved: edges that all go up leave no cycle.
lemma RankedAcyclic(E: set<(nat, nat)>)
  requires forall e :: e in E ==> e.0 < e.1
  ensures forall c :: !Cycle(E, c)
{
  forall c | Cycle(E, c) ensures false {
    Climb(E, c, |c| - 1);
  }
}

lemma Climb(E: set<(nat, nat)>, c: seq<nat>, m: nat)
  requires forall e :: e in E ==> e.0 < e.1
  requires Cycle(E, c) && 1 <= m < |c|
  ensures c[0] < c[m]
{
  if m > 1 {
    Climb(E, c, m - 1);
  }
}
// END SPEC

/* SKELETON · TOSerializable
  Prove the milestones first; they sit after this lemma, in this order. ./check accepts your own
  declarations after END SPEC, so you may change the milestones or add helpers.
  1. Bounds(h, n): induction on n. For n > 0: the lemma at n - 1 (R2), and the step that unfolds
     Run(h[..n]) by one operation (R1). A Read takes the larger value, and a Write that takes
     effect is not below wts[k] (else it is obsolete), so neither map goes down: no Accepted.
                                                                                         R1, R2
  2. EdgeIncreasing(h, i, j): Bounds at the state h[j] was tested in (R3). Admits at j and
     h[j] not obsolete then settle the W-R, R-W and W-W cases by themselves, and Conflict's
     a.t != b.t makes the order strict: no case split.                                       R3
  3. EffIn(h, m): every operation of Eff(h[..m]) is one of h[..m]. The same two steps as 1:
     Eff also peels off the last operation.                                              R1, R2
  4. EffOrdered(h, m): conflicting pairs of Eff(h[..m]) run in timestamp order. It is stated
     for the prefixes h[..m] of ONE h, so Accepted(h) holds at every m. Induction on m: the
     call at m - 1, EffIn at m - 1, and the unfold step. Pairs inside Eff(h[..m - 1]) are then
     done; the new pairs end at h[m - 1], which is in Eff(h[..m]) only if it is not obsolete.
     So, if it is not: name the shorter effective history (var e' := Eff(h[..m - 1]);), then a
     forall statement over the positions p of e' that conflict with h[m - 1] (R5). In its
     body find the position i of e'[p] in h (R4), then call EdgeIncreasing at i and m - 1.
                                                                             R1, R2, R4, R5
  5. TOSerializable: EffOrdered at |h|, then see that h[..|h|] is h (R7), then
     RankedAcyclic(PrecEdges(Eff(h))). Its requires (every edge goes up) needs no step of its
     own: membership in PrecEdges names its two positions, so no `:|` is needed.     R6, R7, W1
  Checkpoints, each a step deleted from the solution. Try one on a copy: tools/check-file
  <copy>. In Bounds, without the call at n - 1 or without the unfold step: two errors, "a
  postcondition could not be proved on this return path", on the `if n > 0` line, related
  location each ensures. In EffIn, without either: one such error. In EdgeIncreasing, without
  the Bounds call, or with it at i or j + 1 instead of j: the same error, on the body's opening
  `{`. In EffOrdered, without the call at m - 1 or without the unfold step: the same error, on
  the line of the `if` before the forall; without the EffIn call: "assertion might not hold"
  at the membership step; without the membership step: "cannot establish the existence of LHS
  values that satisfy the such-that predicate", at the `:|`; without the EdgeIncreasing call:
  "possible violation of postcondition of forall statement", on the forall line; without the
  `if` (the forall for an obsolete h[m - 1] too): "a precondition for this call could not be
  proved" at the EdgeIncreasing call, related location its `requires !Obsolete(…)`. Writing
  Eff(h[..m - 1])[p] in the forall instead of e'[p]: "Could not find a trigger for this
  quantifier", a warning, and warnings fail. In TOSerializable, without the EffOrdered call or
  without the R7 step: "a precondition for this call could not be proved" at the RankedAcyclic
  call, related location its requires; without the RankedAcyclic call: "a postcondition could
  not be proved on this return path", related location the ensures.
*/

// BEGIN SPEC
lemma TOSerializable(h: seq<Op>)
  requires Accepted(h)
  ensures forall c :: !Cycle(PrecEdges(Eff(h)), c)
// END SPEC
{
  EffOrdered(h, |h|);
  // WHY: EffOrdered speaks of Eff(h[..|h|]), the goal of Eff(h); they match only once the
  // verifier sees h[..|h|] == h.
  assert h[..|h|] == h;
  RankedAcyclic(PrecEdges(Eff(h)));
}

// MILESTONE (optional: change or delete)
// After h[..n], every earlier Read is covered by rts and every earlier Write by wts.
lemma Bounds(h: seq<Op>, n: nat)
  requires n <= |h|
  ensures forall i :: 0 <= i < n && h[i].Read? ==>
            h[i].k in Run(h[..n]).rts && Run(h[..n]).rts[h[i].k] >= h[i].t
  ensures forall i :: 0 <= i < n && h[i].Write? ==>
            h[i].k in Run(h[..n]).wts && Run(h[..n]).wts[h[i].k] >= h[i].t
{
  if n > 0 {
    Bounds(h, n - 1);
    // WHY: Run peels off the last operation, so Run(h[..n]) unfolds only once h[..n] minus its
    // last element is seen to be h[..n - 1].
    assert h[..n][..n - 1] == h[..n - 1];
  }
}

// MILESTONE (optional: change or delete)
// A conflicting pair i < j of an accepted history runs in timestamp order, unless h[j] is an
// obsolete write.
lemma EdgeIncreasing(h: seq<Op>, i: nat, j: nat)
  requires Accepted(h) && i < j < |h| && Conflict(h[i], h[j])
  requires !Obsolete(Run(h[..j]), h[j])
  ensures h[i].t < h[j].t
{
  Bounds(h, j);
}

// MILESTONE (optional: change or delete)
// The effective history of a prefix only holds operations of that prefix.
lemma EffIn(h: seq<Op>, m: nat)
  requires m <= |h|
  ensures forall x :: x in Eff(h[..m]) ==> x in h[..m]
{
  if m > 0 {
    EffIn(h, m - 1);
    assert h[..m][..m - 1] == h[..m - 1];
  }
}

// MILESTONE (optional: change or delete)
// Conflicting pairs of the effective history of a prefix run in timestamp order.
lemma EffOrdered(h: seq<Op>, m: nat)
  requires Accepted(h) && m <= |h|
  ensures forall p, q :: 0 <= p < q < |Eff(h[..m])| && Conflict(Eff(h[..m])[p], Eff(h[..m])[q]) ==>
            Eff(h[..m])[p].t < Eff(h[..m])[q].t
{
  if m > 0 {
    EffOrdered(h, m - 1);
    EffIn(h, m - 1);
    assert h[..m][..m - 1] == h[..m - 1];
    // WHY: pairs inside Eff(h[..m - 1]) are the call's; the new ones end at h[m - 1], which is
    // in Eff(h[..m]) only when it is not obsolete. Naming e' gives the forall a trigger.
    var e' := Eff(h[..m - 1]);
    if !Obsolete(Run(h[..m - 1]), h[m - 1]) {
      forall p | 0 <= p < |e'| && Conflict(e'[p], h[m - 1]) ensures e'[p].t < h[m - 1].t {
        // WHY: the membership instantiates EffIn's forall at e'[p] and gives the exists `:|`
        // needs.
        assert e'[p] in h[..m - 1];
        var i :| 0 <= i < m - 1 && h[i] == e'[p];
        EdgeIncreasing(h, i, m - 1);
      }
    }
  }
}

/* SKELETON · RawCycle
  An exists goal: name a history and a walk, then assert the whole conjunction at them (R8).
  1. The history: two keys, each written by both transactions 1 and 2, in opposite orders: on
     key 0 transaction 2 writes first, on key 1 transaction 1 does. There are no Reads, so
     every Write is admitted, and the late write of 1 on key 0 is obsolete (it is not in Eff).
     The walk: 1 -> 2 -> 1.                                                                  R8
  2. Accepted needs the state before each Write: Run of each prefix unfolds only after the R1
     step at that prefix, as in Bounds (some prefixes the verifier sees by itself).          R1
  3. `assert Accepted(h) && Cycle(PrecEdges(h), c);` with your h and c. The two edges need no
     step: each is a conflicting pair at positions the verifier finds.                       R8
  Checkpoints, each a step deleted from the solution. Without the final assert: "a
  postcondition could not be proved on this return path", related location the exists.
  Without one of the needed R1 steps: two errors "assertion might not hold" at the final
  assert, related locations the forall of Accepted and the forall of Cycle.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma RawCycle()
  ensures exists h, c :: Accepted(h) && Cycle(PrecEdges(h), c)
// END SPEC
{
  var h := [Write(2, 0, 0), Write(1, 0, 0), Write(1, 1, 0), Write(2, 1, 0)];
  var c := [1, 2, 1];
  assert h[..2][..1] == h[..1];
  assert h[..3][..2] == h[..2];
  // WHY: the whole conjunction at the witness: the exists is about both halves together.
  assert Accepted(h) && Cycle(PrecEdges(h), c);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything comes from what the replayed state before position j says about the operations
    before j: every earlier Write of k has t <= wts[k], every earlier Read of k has t <= rts[k]
    (Bounds). Admits at j and "not obsolete" compare those with h[j].t (R3). Eff keeps exactly
    the operations that are not obsolete, so its pairs are pairs of h with the later one not
    obsolete: carry that through an induction on the prefix (R2, R4, R5). For RawCycle, two
    writes in each order on two keys make a cycle, and writes alone are never rejected.
H2. Bounds, EffIn: the lemma at n - 1 (R2) plus the unfold step (R1). EdgeIncreasing: Bounds
    at j. EffOrdered(h, m): the call at m - 1, EffIn at m - 1, the unfold step, then, if
    h[m - 1] is not obsolete in Run(h[..m - 1]), a forall statement over the positions p of
    e' = Eff(h[..m - 1]) (R5) whose body asserts e'[p] in h[..m - 1], picks i with `:|` (R4)
    and calls EdgeIncreasing(h, i, m - 1). TOSerializable: EffOrdered(h, |h|), the R7 step,
    RankedAcyclic (R6, W1). RawCycle: R1 steps for the prefixes, then the conjunction (R8).
H3. The forall in EffOrdered, after var e' := Eff(h[..m - 1]);
      forall p | 0 <= p < |e'| && Conflict(e'[p], h[m - 1]) ensures e'[p].t < h[m - 1].t
    TOSerializable's R7 step:  assert h[..|h|] == h;
    RawCycle's history:  [Write(2, 0, 0), Write(1, 0, 0), Write(1, 1, 0), Write(2, 1, 0)],
    with c := [1, 2, 1].
*/
