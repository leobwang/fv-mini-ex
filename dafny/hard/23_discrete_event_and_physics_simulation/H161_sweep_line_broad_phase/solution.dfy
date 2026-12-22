// H161 | Sweep-line broad phase over endpoint events is sound and complete | 45-75 min | inductive invariant design, sweep line, sorted events, positions in a sequence, multiset of pairs, induction over a fold, tie-breaking, exists witness, milestones, collision detection, broad phase
// GOAL
//   The broad phase of a collision engine finds the pairs of boxes that may touch, without
//   testing every pair. A Box(minx, maxx, miny, maxy) is a closed rectangle of integer points;
//   WF(b) (well-formed) says min <= max on both axes. Overlap(a, b): the two boxes share a point;
//   boxes that only touch, at an edge or a corner, overlap. AllPairs(bs) is the set of all pairs
//   (i, j) with i < j whose boxes overlap. The boxes bs come in any order.
//   A vertical line sweeps over the plane from left to right. It stops at every endpoint event
//   Ev(x, start, id): at x it meets the left edge (start) or the right edge (!start) of box id.
//   Before(e, f) orders the events: smaller x first, and at equal x (a tie) a start before an end.
//   SortedEv(ev): no event of the list ev must come before an earlier one. EventsOf(bs, ev, first,
//   last): ev holds the two events of every box, each once, and nothing else; first[i] and last[i]
//   are the places in ev of box i's start event and of its end event.
//   The state St of the sweep holds the active boxes (the line has met their left edge and not yet
//   their right edge) and out, the multiset of all reports so far. A multiset counts how often each
//   element occurs. When box id starts, the sweep compares it with the active boxes only, and on y
//   only (YOverlap); it reports each hit as Norm(a, id), the pair with the smaller index first, and
//   makes id active. When box id ends, it is no longer active. Sweep(bs, ev, k) is the state after
//   the first k events.
//   Prove SweepExact: on well-formed boxes and their sorted events, out is at the end the multiset
//   of the pairs in AllPairs(bs). So nothing else is reported (sound), no overlapping pair is
//   missed (complete), and each is reported once. ({:induction false} turns off Dafny's automatic
//   induction, which here only burns resources or, by luck, closes a part of the proof.)
//   Then prove TiesMatter: if the events are sorted by x only, the sweep can be wrong. Exhibit an
//   example.
//   The proof of SweepExact goes through an invariant Inv that you design. Inv is a hole outside
//   the spec. The three lemmas after it are MILESTONES over it.
//
// GUIDE
//   Entries R1–R7, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Inv, SweepExact and TiesMatter below each have a SKELETON: the order in which those entries
//   are used.

// BEGIN SPEC
// A closed rectangle of integer points with sides parallel to the axes.
datatype Box = Box(minx: int, maxx: int, miny: int, maxy: int)

ghost predicate WF(b: Box) { b.minx <= b.maxx && b.miny <= b.maxy }

predicate YOverlap(a: Box, b: Box) { a.miny <= b.maxy && b.miny <= a.maxy }

ghost predicate Overlap(a: Box, b: Box)
{
  a.minx <= b.maxx && b.minx <= a.maxx && a.miny <= b.maxy && b.miny <= a.maxy
}

// What a brute-force check of every pair would find.
ghost function AllPairs(bs: seq<Box>): set<(int, int)>
{
  set i, j | 0 <= i < j < |bs| && Overlap(bs[i], bs[j]) :: (i, j)
}

// An endpoint event: the sweep line, at x, meets the left (start) or the right (!start) edge of
// box id.
datatype Ev = Ev(x: int, start: bool, id: int)

// e must come before f: smaller x first, and at equal x a start before an end.
predicate Before(e: Ev, f: Ev) { e.x < f.x || (e.x == f.x && e.start && !f.start) }

ghost predicate SortedEv(ev: seq<Ev>)
{
  forall k, l :: 0 <= k < l < |ev| ==> !Before(ev[l], ev[k])
}

// Every event names a box.
ghost predicate IdsOK(bs: seq<Box>, ev: seq<Ev>)
{
  forall k :: 0 <= k < |ev| ==> 0 <= ev[k].id < |bs|
}

// ev holds the two events of every box, each exactly once, and nothing else. The order is free:
// first[i] and last[i] are the places in ev of box i's start event and of its end event.
ghost predicate EventsOf(bs: seq<Box>, ev: seq<Ev>, first: seq<int>, last: seq<int>)
{
  && |first| == |bs| && |last| == |bs|
  && IdsOK(bs, ev)
  && (forall i :: 0 <= i < |bs| ==> 0 <= first[i] < |ev| && ev[first[i]] == Ev(bs[i].minx, true, i))
  && (forall i :: 0 <= i < |bs| ==> 0 <= last[i] < |ev| && ev[last[i]] == Ev(bs[i].maxx, false, i))
  && (forall k :: 0 <= k < |ev| ==> k == if ev[k].start then first[ev[k].id] else last[ev[k].id])
}

// The pair {a, b} with the smaller index first.
function Norm(a: int, b: int): (int, int) { if a <= b then (a, b) else (b, a) }

// The sweep's state: the active boxes, and every report made so far (with repetitions).
datatype St = St(active: set<int>, out: multiset<(int, int)>)

// The reports at the start of box id. Only y is compared. (The range of a makes bs[a] legal.)
function Reports(bs: seq<Box>, active: set<int>, id: int): set<(int, int)>
  requires 0 <= id < |bs|
{
  set a | a in active && 0 <= a < |bs| && YOverlap(bs[a], bs[id]) :: Norm(a, id)
}

function Handle(bs: seq<Box>, s: St, e: Ev): St
  requires 0 <= e.id < |bs|
{
  if e.start then St(s.active + {e.id}, s.out + multiset(Reports(bs, s.active, e.id)))
  else St(s.active - {e.id}, s.out)
}

// The state after the first k events.
function Sweep(bs: seq<Box>, ev: seq<Ev>, k: nat): St
  requires IdsOK(bs, ev) && k <= |ev|
{
  if k == 0 then St({}, multiset{}) else Handle(bs, Sweep(bs, ev, k - 1), ev[k - 1])
}
// END SPEC

/* SKELETON · Inv
  Inv is a hole outside the spec: any Inv that makes the milestones and SweepExact go through is
  fine. It speaks about s, the state after the first k events, so event number l has been handled
  exactly when l < k. The solution has two lines, and says each of them for every index. An
  equation between sets can be right too, but as line 2 it costs the verifier far more.
  1. active: for every int i, i is a member exactly when … Use the two places of box i's events,
     and k. i may be any int, so the bounds of i go first.                                     R1
  2. out: for every int i and j, how often it contains the pair (i, j). Which pairs should have
     been reported after k events, and which later? Write s.out[(i, j)] == if … then 1 else 0;
     "(i, j) in s.out" is too weak.                                                            R2
  3. InvStep: nothing to write once Inv is right. Why it is true is the heart of the sweep line:
     the sorted order, with its tie rule, turns "the start of j comes before the end of i" into
     bs[j].minx <= bs[i].maxx.                                                             R3, R4
  4. InvAt: induction on k. At k == 0 there is nothing to write. For k > 0, in this order: call
     InvAt at k - 1; name the state before the last event, var s := Sweep(bs, ev, k - 1); and
     call InvStep for s and that event, ev[k - 1].                                         R5, W1
  5. InvExact: two multisets are equal if they contain every pair equally often. A forall
     statement over p: (int, int); in its body, split p into its two numbers.              R6, W1
  "Verification out of resource" does not say that your Inv is wrong: the search was too long, and
  how a correct Inv is written can decide that. Write line 2 over two ints i and j, not over a
  pair p with p.0 and p.1, and put the bounds inside each line. If InvAt runs out, check that the
  three lines of step 4 are there in that order; if they are, take extra asserts out. The Traps
  of the cheatsheet have one measured example for InvStep and one for InvAt.
  Checkpoints. The message is "a postcondition could not be proved on this return path" unless
  another one is quoted. All counts are for the solution with one change. First its Inv:
    Inv = true: one error, InvExact, "possible violation of postcondition of forall statement".
    without line 1: one error, InvStep, at line 2: which reports are made depends on active.
    without line 2: one error, InvExact, the forall message again.
    line 1 without the end events: two errors, InvStep, at lines 1 and 2.
    line 1 one place off at the end (box i not active when k is its end's place): one error,
      InvStep, at line 1.
    line 2 without any condition on places: two errors, at line 2: InvStep, and InvAt at k == 0.
    line 2 with <= in place of ==, or with "in": one error, the forall message in InvExact.
  Then the milestones. InvStep without its WF line: one error, at line 1. InvStep without
  SortedEv: two errors, at lines 1 and 2. InvAt with an empty body: two errors, one per line of
  Inv. Without the recursive call: "a precondition for this call could not be proved" twice, at
  the InvStep call. Without the InvStep call: "Verification out of resource", because the verifier
  then tries to redo the work of InvStep inside InvAt. (With the var line left out as well, that
  can even succeed.) InvExact with an empty body: one error; with p not split: the forall message.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/
ghost predicate Inv(bs: seq<Box>, first: seq<int>, last: seq<int>, k: nat, s: St)
  requires |first| == |bs| && |last| == |bs|
{
  && (forall i :: i in s.active <==> 0 <= i < |bs| && first[i] < k <= last[i])
  && (forall i, j :: s.out[(i, j)] ==
        if 0 <= i < j < |bs| && Overlap(bs[i], bs[j]) && first[i] < k && first[j] < k then 1 else 0)
}

// MILESTONE (optional: change or delete)
// One event keeps Inv.
lemma {:induction false} InvStep(bs: seq<Box>, ev: seq<Ev>, first: seq<int>, last: seq<int>,
                                 k: nat, s: St)
  requires forall i :: 0 <= i < |bs| ==> WF(bs[i])
  requires EventsOf(bs, ev, first, last) && SortedEv(ev)
  requires k < |ev| && Inv(bs, first, last, k, s)
  ensures Inv(bs, first, last, k + 1, Handle(bs, s, ev[k]))
{
}

// MILESTONE (optional: change or delete)
// Inv holds after any number of events.
lemma {:induction false} InvAt(bs: seq<Box>, ev: seq<Ev>, first: seq<int>, last: seq<int>, k: nat)
  requires forall i :: 0 <= i < |bs| ==> WF(bs[i])
  requires EventsOf(bs, ev, first, last) && SortedEv(ev)
  requires k <= |ev|
  ensures Inv(bs, first, last, k, Sweep(bs, ev, k))
{
  if k > 0 {
    InvAt(bs, ev, first, last, k - 1);
    // WHY: the name is for the search only. With Sweep(…) written out in the call the proof still
    // verifies, but this lemma then uses most of the resource limit.
    var s := Sweep(bs, ev, k - 1);
    InvStep(bs, ev, first, last, k - 1, s);
  }
}

// MILESTONE (optional: change or delete)
// After the last event, Inv says that the reports are right.
lemma {:induction false} InvExact(bs: seq<Box>, ev: seq<Ev>, first: seq<int>, last: seq<int>, s: St)
  requires EventsOf(bs, ev, first, last) && Inv(bs, first, last, |ev|, s)
  ensures s.out == multiset(AllPairs(bs))
{
  forall p: (int, int) ensures s.out[p] == multiset(AllPairs(bs))[p] {
    var (i, j) := p;  // WHY: names the witnesses i, j that membership in AllPairs asks for.
  }
}

/* SKELETON · SweepExact
  The milestones are the plan: Inv holds after any number of events, and after the last one it says
  that the reports are right.
  1. Call InvAt at the last k.                                                              R5, W1
  2. Call InvExact for the state after the last event.                                      R6, W1
  Checkpoints. The stub as given (Inv still true, empty bodies): three errors, all "a postcondition
  could not be proved on this return path": InvExact, SweepExact and TiesMatter. InvStep and InvAt
  already verify, because any lemma that ensures true does. The solution with this body empty, or
  without step 2: one error, the same message. Without step 1: "a precondition for this call could
  not be proved" twice, once per line of Inv, at the InvExact call.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/
// BEGIN SPEC
lemma {:induction false} SweepExact(bs: seq<Box>, ev: seq<Ev>, first: seq<int>, last: seq<int>)
  requires forall i :: 0 <= i < |bs| ==> WF(bs[i])
  requires EventsOf(bs, ev, first, last) && SortedEv(ev)
  ensures Sweep(bs, ev, |ev|).out == multiset(AllPairs(bs))
// END SPEC
{
  InvAt(bs, ev, first, last, |ev|);
  InvExact(bs, ev, first, last, Sweep(bs, ev, |ev|));
}

/* SKELETON · TiesMatter
  1. Two boxes are enough: they only touch, and in the x direction. Name them, var bs := [ … ];
  2. Name the list of their four events, var ev := [ … ]; sorted by x, but with the tie in the
     wrong order. Then run the sweep on paper: when does each box become active, and when not?
  3. The exists also asks for the places first and last. Assert EventsOf with your lists.      R7
  4. Assert that the missed pair is in AllPairs(bs), and what the state is after the last event:
     assert Sweep(bs, ev, 4) == St(…, …);                                                      R7
  Checkpoints. The empty body (the stub), the two var lines alone, or any one of the three asserts
  left out: one error, "a postcondition could not be proved on this return path". With the tie in
  the right order (and the places changed to match): "assertion might not hold" at the state after
  the last event.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/
// BEGIN SPEC
lemma TiesMatter()
  ensures exists bs: seq<Box>, ev: seq<Ev>, first: seq<int>, last: seq<int> ::
    (forall i :: 0 <= i < |bs| ==> WF(bs[i])) && EventsOf(bs, ev, first, last) &&
    (forall k, l :: 0 <= k < l < |ev| ==> ev[k].x <= ev[l].x) &&
    Sweep(bs, ev, |ev|).out != multiset(AllPairs(bs))
// END SPEC
{
  var bs := [Box(0, 1, 0, 0), Box(1, 2, 0, 0)];
  var ev := [Ev(0, true, 0), Ev(1, false, 0), Ev(1, true, 1), Ev(2, false, 1)];
  assert EventsOf(bs, ev, [0, 2], [1, 3]);
  assert (0, 1) in AllPairs(bs);
  assert Sweep(bs, ev, 4) == St({}, multiset{});
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Draw three boxes, write down their six events in order, and next to each event the state after
    it. For active, ask what must have happened to box i, and what must not have happened yet
    (R1). For out, ask at which event the pair (i, j) is reported: it is the later one of two
    starts. For TiesMatter, let one box end where the other one starts.
H2. Box i is active after k events when its start is among the first k and its end is not: two
    comparisons with k (R1). The pair (i, j) counts once when i < j, both boxes have started and
    they overlap on both axes, and zero times otherwise (R2). The sweep never compares x; that
    part of Overlap comes from the places, by R3 and R4. InvAt is W1_play, and InvExact and
    SweepExact share the body of W1_score, with Inv for Fair and Sweep for Play. TiesMatter is R7
    twice: a predicate at named lists, and the end of a run.
H3. Line 1:  forall i :: i in s.active <==> 0 <= i < |bs| && first[i] < k <= last[i]
    Line 2:  forall i, j :: s.out[(i, j)] == if … then 1 else 0, where … is 0 <= i < j < |bs|,
             Overlap(bs[i], bs[j]), first[i] < k and first[j] < k.
    InvAt, for k > 0:  InvAt(bs, ev, first, last, k - 1);
                       var s := Sweep(bs, ev, k - 1);
                       InvStep(bs, ev, first, last, k - 1, s);
    InvExact:  forall p: (int, int) ensures s.out[p] == multiset(AllPairs(bs))[p]
                 { var (i, j) := p; }
    TiesMatter:  boxes Box(0, 1, 0, 0) and Box(1, 2, 0, 0); the events of box 0 first, then those
    of box 1, so first is [0, 2] and last is [1, 3].
*/
