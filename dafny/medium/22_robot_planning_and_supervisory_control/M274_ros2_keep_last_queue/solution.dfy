// M274 | ROS 2 KEEP_LAST(depth) subscription queue | 15-20 min | fold over an event sequence, inductive invariant, sequence extensionality, index mapping, membership and index facts, helper lemmas, induction on a prefix, {:induction false}, ROS 2 QoS, middleware, robotics
// GOAL
//   A ROS 2 subscription with history policy KEEP_LAST(depth) keeps at most depth unread
//   messages: when a message arrives and the queue would hold more than depth, the OLDEST one is
//   dropped. Named subset: one publisher, one subscription, no loss besides that drop
//   (reliability and durability are not modelled). A message is identified by its publish
//   sequence number 0, 1, 2, …. The state St(q, next, out) holds the queue q (oldest first), the
//   number next the publisher gives its next message, and out, the numbers the subscriber has
//   taken so far, in the order it took them. An Event is Pub (publish message next: append it to
//   q, drop q's oldest if q now holds more than d, increment next) or Take (if q is nonempty,
//   move its oldest message to the end of out). Step(d, s, e) applies one event with depth d,
//   and Run(d, evs) is the state after the events evs, starting from St([], 0, []). Incr(s): s is
//   strictly increasing. The invariant Inv(d, s) is given: q holds at most d messages, out + q
//   (delivered, then still queued) is strictly increasing, and every number in it is below next.
//   Prove (1) StepInv: one event keeps Inv; (2) RunInv: Inv holds after any events; (3)
//   InOrderOnce: the subscriber receives messages in publish order and never one twice,
//   Incr(Run(d, evs).out), however the events interleave and however many messages were dropped.
//   ROS 2 requires depth >= 1; the proofs work for every d: nat. RunInv carries
//   {:induction false}, which turns off Dafny's automatic induction on it, so its proof makes
//   its own recursive call.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// A subscription event: the publisher publishes its next message, or the subscriber takes one.
datatype Event = Pub | Take

// The queue (oldest first), the next sequence number to publish, the numbers taken so far.
datatype St = St(q: seq<int>, next: int, out: seq<int>)

// One event with history depth d. Pub appends next and drops the oldest if the queue is over d.
function Step(d: nat, s: St, e: Event): St
{
  match e
  case Pub =>
    var q := s.q + [s.next];
    St(if |q| > d then q[1..] else q, s.next + 1, s.out)
  case Take =>
    if |s.q| == 0 then s else St(s.q[1..], s.next, s.out + [s.q[0]])
}

// The state after the events evs, from an empty queue. It peels off the LAST event.
function Run(d: nat, evs: seq<Event>): St
{
  if |evs| == 0 then St([], 0, []) else Step(d, Run(d, evs[..|evs| - 1]), evs[|evs| - 1])
}

// s is strictly increasing.
ghost predicate Incr(s: seq<int>)
{
  forall i, j :: 0 <= i < j < |s| ==> s[i] < s[j]
}

// The invariant: at most d queued, delivered-then-queued strictly increasing, all below next.
ghost predicate Inv(d: nat, s: St)
{
  |s.q| <= d && Incr(s.out + s.q) && forall x :: x in s.out + s.q ==> x < s.next
}
// END SPEC

/* SKELETON · StepInv
  The exercise is W1 (an unbounded line) plus the drop that makes the queue KEEP_LAST.
  1. Split on the event with `match e`, as W1 does. In each case Step unfolds by itself.      W1
  2. Take, when q is nonempty: out + [q[0]] then q[1..] is out + q cut in another place.
     One extensionality assert, and both Inv conjuncts carry over.                      R1, W1
  3. Pub, first without the drop. Name the appended queue (q := s.q + [s.next], as Step
     does). Rewrite out + q as (out + s.q) + [next] (an R1-style assert), then append next,
     which is above every number in out + s.q. That append is a helper lemma you write
     outside the spec regions, proved by the R2 step.                                   R2, W1
  4. Pub with the drop (|q| > d): the queue loses q[0], the element right after out. A second
     helper (statement yours: from Incr(out + q) to Incr(out + q[1..])) maps each position
     of the shorter sequence to one of the longer, as R3 does; the bound conjunct needs a
     membership-subset assert, as R4 does.                                               R3, R4
  Checkpoints, each on a copy of the solution with one piece removed. Without the Take
  assert: two errors "a postcondition could not be proved on this return path" at
  `if |s.q| > 0 {`, related locations Inv's Incr conjunct and its bound conjunct. Without the
  call of the append helper: that error at the `if` of the Pub case's `if |q| > d {` (the path
  with no drop, related location the Incr conjunct), and "a precondition for this call could
  not be proved" at the call of the drop helper. Without the assert before that call: those
  two errors, plus a third, the postcondition error at the `{` of `if |q| > d {` (the drop
  path), related location the bound conjunct. Without the call of the drop helper: the
  postcondition error at the `{` of `if |q| > d {`, related location the Incr conjunct.
  Without the membership assert: the same error, related location the bound conjunct. A
  helper with an empty body: the postcondition error at its own `{`.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// WHY: Incr is written with indices and the bound with `in`; mentioning s[i] in s joins them.
lemma IncrSnoc(s: seq<int>, v: int)
  requires Incr(s)
  requires forall x :: x in s ==> x < v
  ensures Incr(s + [v])
{
  assert forall i :: 0 <= i < |s| ==> s[i] in s;
}

// Dropping the element just after a keeps the order: position i of the shorter sequence is
// position i (before the gap) or i + 1 (after it) of the longer one.
lemma IncrDrop(a: seq<int>, b: seq<int>)
  requires Incr(a + b) && |b| > 0
  ensures Incr(a + b[1..])
{
  assert forall i :: 0 <= i < |a| + |b| - 1 ==> (a + b[1..])[i] == (a + b)[if i < |a| then i else i + 1];
}

// BEGIN SPEC
lemma StepInv(d: nat, s: St, e: Event)
  requires Inv(d, s)
  ensures Inv(d, Step(d, s, e))
// END SPEC
{
  match e
  case Pub =>
    var q := s.q + [s.next];
    assert s.out + q == (s.out + s.q) + [s.next];
    IncrSnoc(s.out + s.q, s.next);
    if |q| > d {
      IncrDrop(s.out, q);
      assert forall x :: x in s.out + q[1..] ==> x in s.out + q;
    }
  case Take =>
    if |s.q| > 0 {
      assert (s.out + [s.q[0]]) + s.q[1..] == s.out + s.q;
    }
}

/* SKELETON · RunInv
  1. Induction from the end, as Run is defined: when |evs| > 0, the recursive call on
     evs[..|evs| - 1] gives Inv of the state before the last event.                       R5, W2
  2. Then StepInv on that state and the last event gives Inv of Run(d, evs).                   W2
  The base case (no events) needs no step: Inv(d, St([], 0, [])) is known by unfolding.
  Checkpoints. Without the recursive call: three errors "a precondition for this call could
  not be proved" at the StepInv call, one per Inv conjunct. Without the StepInv call: two
  errors "a postcondition could not be proved on this return path" at `if |evs| > 0 {`,
  related locations the Incr and bound conjuncts (the length bound follows by itself).
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} RunInv(d: nat, evs: seq<Event>)
  ensures Inv(d, Run(d, evs))
// END SPEC
{
  if |evs| > 0 {
    RunInv(d, evs[..|evs| - 1]);
    StepInv(d, Run(d, evs[..|evs| - 1]), evs[|evs| - 1]);
  }
}

/* SKELETON · InOrderOnce
  1. Call RunInv at evs: Incr(out + q) of the final state is now known.                       W2
  2. Incr(out) is about the front part of out + q: link each out[i] to (out + q)[i], as R6
     does (naming the state, var s := Run(d, evs);, keeps the assert short).                R6, W2
  Checkpoints. Without the RunInv call, or without the R6-style assert: "a postcondition could
  not be proved on this return path" at InOrderOnce's opening `{`.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma InOrderOnce(d: nat, evs: seq<Event>)
  ensures Incr(Run(d, evs).out)
// END SPEC
{
  RunInv(d, evs);
  var s := Run(d, evs);
  assert forall i :: 0 <= i < |s.out| ==> (s.out + s.q)[i] == s.out[i];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. StepInv is W1 with Incr for Desc, `<` for `>`, plus the drop of q[0] (R3, R4). RunInv and
    InOrderOnce are W2_good and W2_served.
H2. Two helpers outside the spec: IncrSnoc(s, v) (Incr(s) and every x in s below v give
    Incr(s + [v]); R2's step) and IncrDrop(a, b) (Incr(a + b) and |b| > 0 give
    Incr(a + b[1..]); R3's index map with b[0] in the role of c). In StepInv's Pub case:
    assert out + q == (out + s.q) + [next], call IncrSnoc, and when |q| > d call IncrDrop and
    assert the membership subset (R4).
H3. IncrDrop's step: assert forall i :: 0 <= i < |a| + |b| - 1 ==>
      (a + b[1..])[i] == (a + b)[if i < |a| then i else i + 1];
    Drop case: IncrDrop(s.out, q); assert forall x :: x in s.out + q[1..] ==> x in s.out + q;
    Take case: assert (s.out + [s.q[0]]) + s.q[1..] == s.out + s.q;
    InOrderOnce: RunInv(d, evs); then with s := Run(d, evs),
      assert forall i :: 0 <= i < |s.out| ==> (s.out + s.q)[i] == s.out[i];
*/
