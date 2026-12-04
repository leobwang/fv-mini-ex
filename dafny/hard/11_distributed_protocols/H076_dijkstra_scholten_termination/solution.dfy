// H076 | No false termination detection | 45-90 min | state machine, counting channel, inductive invariant design, conservation invariant, ghost ranks, minimal element, forall instantiation, per-step lemmas, induction over a behavior, milestones, distributed protocols
// GOAL
//   Dijkstra-Scholten termination detection on 3 nodes (ids 0, 1, 2; node 0 is the root). Only
//   the root is active at the start. An active node may send work to another node and may go
//   passive; a passive node becomes active again only by receiving work. The computation has
//   terminated when every node is passive and no work is in flight; the root must detect that,
//   never too early. Node i keeps active[i], deficit[i] (an int: work messages it sent that are
//   not yet acknowledged) and parent[i] (-1: i is disengaged; otherwise the node whose work
//   engaged it). A node is engaged when it is the root or has a parent. Channel: work[i][j] and
//   ack[i][j] count the work and ack messages in flight from i to j. A send adds 1 and a receive
//   subtracts 1: no message is lost or duplicated, and order does not matter. (Not the topic's
//   set network: there a duplicated ack would let a node detach early.)
//   Steps, each with its parameters (Next is one step of some kind):
//     SendWork(i, j): i is active, j != i; deficit[i] + 1 and work[i][j] + 1.
//     RecvWork(i, j): a work message from j reaches i, which becomes active. If i is a
//       disengaged non-root, it attaches (parent[i] := j); otherwise it acks at once
//       (ack[i][j] + 1).
//     RecvAck(i, j): an ack from j reaches i; deficit[i] - 1.
//     GoPassive(i): i stops being active.
//     Detach(i): i is a non-root with a parent, passive, with deficit 0; it acks its parent
//       (ack[i][parent[i]] + 1) and disengages (parent[i] := -1).
//     Announce: the root is passive with deficit 0; terminated := true.
//   Two ghost fields record attach order: an attaching node gets rank nextRank, and nextRank
//   grows by 1. The protocol never reads them. Init: only the root is active, every count and
//   deficit is 0, no node has a parent, every rank is 0 and nextRank is 1, terminated is false.
//   WF(s): every per-node seq has length 3, and every parent is -1 or a node. Safety(s): once
//   terminated is set, every node is passive and no work is in flight. A behavior b
//   (IsBehavior, as in E108) starts in Init and takes Next steps. Prove NoFalseTermination:
//   every state of every behavior is safe.
//   Safety alone is not inductive. Inv, the inductive invariant, is yours to design: a hole
//   outside the spec. The milestones are its obligations, plus two helpers.
//
// GUIDE
//   Entries R1, R2 and W1 (a club whose members sponsor each other): one per construct, each an
//   experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used. Inv and each
//   MILESTONE have their own short plan.

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N

datatype State = State(
  active: seq<bool>,
  parent: seq<int>,
  deficit: seq<int>,
  work: seq<seq<nat>>,
  ack: seq<seq<nat>>,
  terminated: bool,
  ghost rank: seq<nat>,
  ghost nextRank: nat)

ghost predicate WF(s: State)
{
  && |s.active| == N && |s.parent| == N && |s.deficit| == N && |s.rank| == N
  && |s.work| == N && |s.ack| == N
  && (forall i: Node :: |s.work[i]| == N && |s.ack[i]| == N)
  && (forall i: Node :: -1 <= s.parent[i] < N)
}

ghost predicate Init(s: State)
{
  && s.active == [true, false, false]
  && s.parent == [-1, -1, -1]
  && s.deficit == [0, 0, 0]
  && s.work == [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
  && s.ack == [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
  && !s.terminated
  && s.rank == [0, 0, 0]
  && s.nextRank == 1
}

// c with entry [i][j] one higher
ghost function Inc(c: seq<seq<nat>>, i: Node, j: Node): seq<seq<nat>>
  requires |c| == N && |c[i]| == N
{
  c[i := c[i][j := c[i][j] + 1]]
}

// c with entry [i][j] one lower
ghost function Dec(c: seq<seq<nat>>, i: Node, j: Node): seq<seq<nat>>
  requires |c| == N && |c[i]| == N && c[i][j] > 0
{
  c[i := c[i][j := c[i][j] - 1]]
}

ghost predicate SendWork(s: State, s': State, i: Node, j: Node)
{
  && WF(s)
  && s.active[i] && i != j
  && s' == s.(deficit := s.deficit[i := s.deficit[i] + 1], work := Inc(s.work, i, j))
}

ghost predicate RecvWork(s: State, s': State, i: Node, j: Node)
{
  && WF(s)
  && s.work[j][i] > 0
  && if i != 0 && s.parent[i] == -1 then
       // i attaches: j becomes its parent, and i is stamped with the next rank
       s' == s.(work := Dec(s.work, j, i), active := s.active[i := true],
                parent := s.parent[i := j], rank := s.rank[i := s.nextRank],
                nextRank := s.nextRank + 1)
     else
       // i is the root or already has a parent: it acks the work at once
       s' == s.(work := Dec(s.work, j, i), active := s.active[i := true],
                ack := Inc(s.ack, i, j))
}

ghost predicate RecvAck(s: State, s': State, i: Node, j: Node)
{
  && WF(s)
  && s.ack[j][i] > 0
  && s' == s.(ack := Dec(s.ack, j, i), deficit := s.deficit[i := s.deficit[i] - 1])
}

ghost predicate GoPassive(s: State, s': State, i: Node)
{
  && WF(s)
  && s.active[i]
  && s' == s.(active := s.active[i := false])
}

ghost predicate Detach(s: State, s': State, i: Node)
{
  && WF(s)
  && i != 0 && s.parent[i] != -1
  && !s.active[i] && s.deficit[i] == 0
  && s' == s.(ack := Inc(s.ack, i, s.parent[i]), parent := s.parent[i := -1])
}

ghost predicate Announce(s: State, s': State)
{
  && WF(s)
  && !s.active[0] && s.deficit[0] == 0
  && s' == s.(terminated := true)
}

ghost predicate Next(s: State, s': State)
{
  || (exists i: Node, j: Node :: SendWork(s, s', i, j))
  || (exists i: Node, j: Node :: RecvWork(s, s', i, j))
  || (exists i: Node, j: Node :: RecvAck(s, s', i, j))
  || (exists i: Node :: GoPassive(s, s', i))
  || (exists i: Node :: Detach(s, s', i))
  || Announce(s, s')
}

ghost predicate Safety(s: State)
{
  && WF(s)
  && (s.terminated ==>
        && (forall i: Node :: !s.active[i])
        && (forall i: Node, j: Node :: s.work[i][j] == 0))
}

ghost predicate IsBehavior(b: seq<State>)
{
  |b| >= 1 && Init(b[0]) && forall k :: 0 <= k < |b| - 1 ==> Next(b[k], b[k + 1])
}
// END SPEC

ghost predicate Engaged(s: State, i: Node)
  requires WF(s)
{
  i == 0 || s.parent[i] != -1
}

// The three terms of node i's deficit, each written out for the 3 nodes.
ghost function Out(s: State, i: Node): int
  requires WF(s)
{
  s.work[i][0] + s.work[i][1] + s.work[i][2]
}

ghost function AcksIn(s: State, i: Node): int
  requires WF(s)
{
  s.ack[0][i] + s.ack[1][i] + s.ack[2][i]
}

ghost function Kids(s: State, i: Node): int
  requires WF(s)
{
  (if s.parent[0] == i then 1 else 0) + (if s.parent[1] == i then 1 else 0)
    + (if s.parent[2] == i then 1 else 0)
}

/* Inv: the inductive invariant. Write its body; `true` is the hole.
  Roles of its conjuncts (the SKELETON below says how to find each one; the formulas are yours):
    (a) well-formedness: WF;
    (b) deficit accounting: what node i's deficit equals, in terms of the current state;
    (c) engagement: which nodes must be engaged, so that a test of deficit 0 can be trusted;
    (d) no cycles: the parent pointers never go round in a circle (use the ghost ranks);
    (e) rank bookkeeping: what lets an attaching node's new rank keep (d);
    (f) after terminated: Safety's own facts.
*/
ghost predicate Inv(s: State)
{
  // (a) well-formedness
  && WF(s)
  // (b) deficit accounting: work out, acks on their way back, children still attached
  && (forall i: Node :: s.deficit[i] == Out(s, i) + AcksIn(s, i) + Kids(s, i))
  // (c) an active node is engaged
  && (forall i: Node :: s.active[i] ==> Engaged(s, i))
  // (c) a node that waits for acks is engaged (so Detach cannot drop it)
  && (forall i: Node :: s.deficit[i] > 0 ==> Engaged(s, i))
  // (d) the parent tree: a parent was ranked before its child (so there are no cycles)
  && (forall i: Node :: s.parent[i] != -1 ==> s.rank[s.parent[i]] < s.rank[i])
  // (e) every engaged node's rank is below nextRank (so a newcomer ranks after its parent)
  && (forall i: Node :: Engaged(s, i) ==> s.rank[i] < s.nextRank)
  // (f) after terminated: no node is active and no work is in flight (Safety itself)
  && (s.terminated ==>
        && (forall i: Node :: !s.active[i])
        && (forall i: Node, j: Node :: s.work[i][j] == 0))
}

// MILESTONE (optional: change or delete)
// The start state satisfies Inv.
lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{
}

// MILESTONE (optional: change or delete)
// Every kind of step keeps Inv: split Next (M127's R3), one helper lemma per kind of step.
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
  // WHY: all six cases in one lemma run out of resources; one lemma per step stays small.
  if exists i: Node, j: Node :: SendWork(s, s', i, j) {
    var i: Node, j: Node :| SendWork(s, s', i, j);
    StepSendWork(s, s', i, j);
  } else if exists i: Node, j: Node :: RecvWork(s, s', i, j) {
    var i: Node, j: Node :| RecvWork(s, s', i, j);
    StepRecvWork(s, s', i, j);
  } else if exists i: Node, j: Node :: RecvAck(s, s', i, j) {
    var i: Node, j: Node :| RecvAck(s, s', i, j);
    StepRecvAck(s, s', i, j);
  } else if exists i: Node :: GoPassive(s, s', i) {
    var i: Node :| GoPassive(s, s', i);
    StepGoPassive(s, s', i);
  } else if exists i: Node :: Detach(s, s', i) {
    var i: Node :| Detach(s, s', i);
    StepDetach(s, s', i);
  } else {
    StepAnnounce(s, s');
  }
}

// MILESTONE (optional: change or delete)
// Inv gives Safety.
lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
{
}

// MILESTONE (optional: change or delete)
// The minimal-element argument: when the root is passive and owes nothing, no other node is
// engaged. (An engaged non-root of least rank would have the root as its parent. Why can the
// root then not have deficit 0? Inv must say.)
lemma RootAloneWhenIdle(s: State)
  requires Inv(s) && WF(s) && !s.active[0] && s.deficit[0] == 0
  ensures forall i: Node :: i != 0 ==> s.parent[i] == -1
{
  // WHY: puts deficit[1] and deficit[2] in the proof, so the accounting forall fires there and
  // a child counts in its parent's deficit. Without it the proof passes on the default solver
  // seed but fails on 7 of 16 seeds.
  assert s.deficit[1] >= 0 && s.deficit[2] >= 0;
}

// MILESTONE (optional: change or delete)
// Inv at every index of a behavior: induction on k, as in E108.
lemma InvAt(b: seq<State>, k: int)
  requires IsBehavior(b) && 0 <= k < |b|
  ensures Inv(b[k])
{
  if k == 0 {
    InitInv(b[0]);
  } else {
    InvAt(b, k - 1);
    InvStep(b[k - 1], b[k]);
  }
}

lemma StepSendWork(s: State, s': State, i: Node, j: Node)
  requires Inv(s) && SendWork(s, s', i, j)
  ensures Inv(s')
{
}

lemma StepRecvWork(s: State, s': State, i: Node, j: Node)
  requires Inv(s) && RecvWork(s, s', i, j)
  ensures Inv(s')
{
  // WHY: both cases of RecvWork in one proof exceed the strict resource limit (5M units);
  // one lemma per case costs about a quarter of it.
  if i != 0 && s.parent[i] == -1 {
    StepAttach(s, s', i, j);
  } else {
    StepRecvWorkAck(s, s', i, j);
  }
}

lemma StepAttach(s: State, s': State, i: Node, j: Node)
  requires Inv(s) && RecvWork(s, s', i, j) && i != 0 && s.parent[i] == -1
  ensures Inv(s')
{
  // WHY: (d) after the attach needs "no node has i as its parent yet", which is (b) at i (i is
  // disengaged, so its deficit is 0). This puts deficit[i] in the proof (R2). With this Inv the
  // empty body also verifies; with (c) written as deficit[i] != 0 ==> Engaged, it does not.
  assert s.deficit[i] == 0;
}

lemma StepRecvWorkAck(s: State, s': State, i: Node, j: Node)
  requires Inv(s) && RecvWork(s, s', i, j) && !(i != 0 && s.parent[i] == -1)
  ensures Inv(s')
{
  // WHY: one of j's work messages becomes an ack back to j. The empty body verifies on the
  // default solver seed but runs out of resource on others; this puts j's terms in (R2).
  assert Out(s', j) + AcksIn(s', j) == Out(s, j) + AcksIn(s, j);
}

lemma StepRecvAck(s: State, s': State, i: Node, j: Node)
  requires Inv(s) && RecvAck(s, s', i, j)
  ensures Inv(s')
{
}

lemma StepGoPassive(s: State, s': State, i: Node)
  requires Inv(s) && GoPassive(s, s', i)
  ensures Inv(s')
{
}

lemma StepDetach(s: State, s': State, i: Node)
  requires Inv(s) && Detach(s, s', i)
  ensures Inv(s')
{
}

lemma StepAnnounce(s: State, s': State)
  requires Inv(s) && Announce(s, s')
  ensures Inv(s')
{
  // WHY: Dafny finds this argument alone for 3 nodes; the call makes a missing (d) fail once,
  // at RootAloneWhenIdle, and not also twice here.
  RootAloneWhenIdle(s);
  forall i: Node, j: Node
    ensures s.work[i][j] == 0
  {
    // WHY: the accounting forall fires only at a deficit term that is in the proof.
    assert s.deficit[i] == 0;
  }
}

/* SKELETON · NoFalseTermination
  Safety alone is not inductive: from a safe state that no run reaches, a step can break it.
  So: an invariant Inv of every reachable state, its three obligations, and Inv carried along
  the behavior. Prove the milestones above (or your own versions of them) in this order:
  1. Inv: the roles (a)-(f) named in its comment. Find each conjunct by asking what some step
     needs that the conjuncts so far do not give:
       (b) deficit[i] must equal something you can read off the current state. List every
           step that changes deficit[i], and every step that changes what it must equal.
           What does each add or remove? Watch the attach case of RecvWork: it uses up one
           of j's work messages and sends no ack back until i detaches. Write every sum with
           one explicit summand per node (0, 1, 2), not a recursive sum.                   R2
       (c) Detach and Announce trust deficit 0, and no step ever checks whether a node is
           engaged. Which nodes would make those two steps unsafe if they were not?
       (d) an order on the ghost ranks that every parent pointer respects.                 R1
       (e) the attach case of RecvWork sets rank[i] := nextRank and parent[i] := j. What
           must Inv already say about j for (d) to hold afterwards?                        W1
       (f) after Announce: Safety's two facts.
  2. One helper lemma per kind of step: requires Inv(s) && <Step>(s, s', params), ensures
     Inv(s'). With the right Inv most need one assert or none (Announce: step 5). A
     failure's related location is the conjunct of Inv that the step could not keep:
     something it relies on is missing (W1). RecvWork has two cases (attach, or ack at
     once): one lemma per case keeps each proof small. The attach case keeps (d) only
     because i has no children yet, and that is (b) at i (a disengaged node's deficit is 0):
     one assert that mentions deficit[i] puts it in. Whether the empty body verifies without
     it depends on how (b) and (c) are worded. The ack-at-once case moves one of j's
     messages: an assert over s and s' that this leaves the message terms of j's
     accounting balanced makes it robust.                                           W1, R2
  3. InvStep: split Next as in M127 (if exists … { var … :| …; … } else if …) and call the
     step's lemma in each branch.                                                    M127, W1
  4. RootAloneWhenIdle: R1's argument on the parent pointers. Dafny does the case analysis
     itself, and with the solution's Inv the empty body verifies on the default solver seed.
     To make it robust (it fails on 7 of 16 seeds), put (b) at nodes 1 and 2 in the proof:
     one assert that mentions deficit[1] and deficit[2].                               R1, R2
  5. The Announce lemma: the next state must satisfy Safety's two facts. Call
     RootAloneWhenIdle for the other nodes' state. For 3 nodes Dafny also finds that argument
     without the call; with the call, a missing (d) is reported once, at RootAloneWhenIdle,
     and not also twice in the Announce lemma. Then a forall statement over i and j with
     ensures s.work[i][j] == 0, whose body mentions the term that (b) needs.           R1, R2
  6. InitInv and InvSafe: empty bodies, once Inv is right. InvAt: induction on k (E108).
  7. NoFalseTermination: a forall statement over k, with InvAt and InvSafe in its body.  E108
  Checkpoints, each one change to the solution (its Inv has the roles above, one conjunct
  each except (c), which has two; its step lemmas are StepSendWork, StepAttach,
  StepRecvWorkAck, StepAnnounce, …). "Seed n" means the pinned binary run by hand:
  .toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 --boogie -randomSeed:n
  --boogie -randomizeVcIterations:1 <path to problem.dfy>; every other result is ./check's.
  - The stub as given (Inv still true): seven errors, all "a postcondition could not be proved
    on this return path": five at InvSafe (related locations: the length conjuncts of WF for
    parent, deficit, rank, work and ack), one at RootAloneWhenIdle, one at
    NoFalseTermination. InitInv, InvStep and InvAt already verify: any lemma about true does,
    so an empty milestone that passes is not done until Inv is.
  - InvStep with every case inline (or an empty body): "Verification out of resource
    (InvStep)". Use the per-step lemmas.
  - Without (b): seven errors. At RootAloneWhenIdle, the postcondition and two "assertion
    might not hold" at its assert; at StepAttach, a postcondition (related location: (d)) and
    "assertion might not hold" at its assert; at StepAnnounce, "possible violation of
    postcondition of forall statement" and "assertion might not hold" at its assert.
  - (b) without its third term (the children of i, Kids): four errors, all "a postcondition
    could not be proved on this return path": RootAloneWhenIdle (related location: its
    ensures), StepAttach twice (related locations: (b) and (d)) and StepDetach (related
    location: (b)).
  - Without the first conjunct of (c): two errors. StepSendWork (related location: the second
    conjunct of (c)) and StepAnnounce (related location: forall i: Node :: !s.active[i] in
    Inv). Without the second conjunct of (c): four errors, at RootAloneWhenIdle, at StepAttach
    (related location: (d)) and at its assert, and at StepAnnounce's assert.
  - Without (d): one error, at RootAloneWhenIdle (related location: its ensures). Without (e):
    one error, at StepAttach (related location: (d)).
  - Without (f): two errors, at InvSafe (related locations: Safety's two foralls).
  - StepAttach without its assert: verifies, also on seeds 0 to 15. With the second conjunct
    of (c) written s.deficit[i] != 0 ==> Engaged(s, i), or with (e) about every node: with the
    assert it verifies; without it, a postcondition error (related location: (d)).
  - StepRecvWorkAck with an empty body: verifies; at seed 3, "Verification out of resource
    (StepRecvWorkAck)".
  - RootAloneWhenIdle with an empty body: verifies; at seed 2, a postcondition error (related
    location: its ensures).
  - StepAnnounce without the RootAloneWhenIdle call: verifies. Without the call and without
    (d): three errors, at RootAloneWhenIdle's ensures, at StepAnnounce (related location:
    forall i: Node :: !s.active[i] in Inv) and at its assert.
  - StepAnnounce without the assert in the forall body: "possible violation of postcondition of
    forall statement" at its ensures. Without the whole forall statement: a postcondition
    error, related location forall i: Node, j: Node :: s.work[i][j] == 0 in Inv.
  - InvAt without the recursive call: five "a precondition for this call could not be proved"
    at the InvStep call, one per conjunct of Inv it could not show. Without the InvStep call:
    "Verification out of resource (InvAt)".
  - NoFalseTermination with an empty body: "a postcondition could not be proved on this return
    path" (related location: its ensures).
*/

// BEGIN SPEC
lemma NoFalseTermination(b: seq<State>)
  requires IsBehavior(b)
  ensures forall k :: 0 <= k < |b| ==> Safety(b[k])
// END SPEC
{
  forall k | 0 <= k < |b|
    ensures Safety(b[k])
  {
    InvAt(b, k);
    InvSafe(b[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not induct on Safety: design Inv. For each step ask what it needs that Safety does not
    give. Detach and Announce trust deficit 0, so Inv must say exactly what a deficit counts.
    A cycle of parents would let the root be idle while others still work (R1). An attaching
    node's parent must already be ranked (W1). Prove one lemma per kind of step.
H2. Inv: WF; deficit[i] == (work i sent, in flight) + (acks in flight to i) + (number of
    children of i); active ==> engaged; deficit > 0 ==> engaged; a parent's rank is below its
    child's; an engaged node's rank is below nextRank; terminated ==> Safety's two facts.
    Engaged(s, i) is i == 0 || parent[i] != -1. Every step lemma has an empty body except
    Announce's, which needs R2 at deficit[i]; the attach case of RecvWork, robust with R2 at
    deficit[i] (no children yet); and the ack-at-once case, robust with R2 at j's message
    terms. RootAloneWhenIdle needs R2 at deficit[1] and deficit[2].
H3. Out(s, i) == s.work[i][0] + s.work[i][1] + s.work[i][2]
    AcksIn(s, i) == s.ack[0][i] + s.ack[1][i] + s.ack[2][i]
    Kids(s, i) == (if s.parent[0] == i then 1 else 0) + (if s.parent[1] == i then 1 else 0)
                  + (if s.parent[2] == i then 1 else 0)
    Inv: && WF(s) && (forall i: Node :: s.deficit[i] == Out(s, i) + AcksIn(s, i) + Kids(s, i))
         && (forall i: Node :: s.active[i] ==> Engaged(s, i))
         && (forall i: Node :: s.deficit[i] > 0 ==> Engaged(s, i))
         && (forall i: Node :: s.parent[i] != -1 ==> s.rank[s.parent[i]] < s.rank[i])
         && (forall i: Node :: Engaged(s, i) ==> s.rank[i] < s.nextRank)
         && (s.terminated ==> (forall i: Node :: !s.active[i])
                              && (forall i: Node, j: Node :: s.work[i][j] == 0))
    RootAloneWhenIdle:  assert s.deficit[1] >= 0 && s.deficit[2] >= 0;
    RecvWork, attach:  assert s.deficit[i] == 0;
    RecvWork, ack at once:  assert Out(s', j) + AcksIn(s', j) == Out(s, j) + AcksIn(s, j);
    Announce:  RootAloneWhenIdle(s);
               forall i: Node, j: Node ensures s.work[i][j] == 0 { assert s.deficit[i] == 0; }
*/
