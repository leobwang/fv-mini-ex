// H080 | Chandy-Lamport snapshot conserves money | 90-120 min | state machine, FIFO channels, ghost message tag, sums over sequences, append lemma by induction, channel-shape invariant, exists witness, invariant design, behavior induction, milestones
// GOAL
//   Chandy-Lamport's snapshot on 3 nodes (ids 0, 1, 2) that pass money around a one-way ring:
//   node i sends to Succ(i), and node 2 is followed by 0. A state s holds, for each node i:
//   bal[i] (a nat), the money i holds; chan[i], i's one incoming channel, from the node before
//   it; recorded[i] and rec[i], whether i has recorded its balance and the balance it recorded;
//   markerSeen[i], whether i has received the Marker; and recChan[i], the money i recorded as in
//   flight on chan[i]. WF(s): each of these six seqs has length N. A channel is a FIFO queue (a
//   seq<Msg>, head first) that never loses, duplicates or reorders: a send appends at the end, a
//   receive takes the head. A message is Money(amt, pre) or the Marker. pre is a ghost tag that
//   no node reads: true when the sender had not recorded yet when it sent the money. Sum(v)
//   adds up a seq of nats; InFlight(c) is the money in the Money messages of channel c. T is the
//   total money. Init: Sum(bal) == T, every channel empty, no node has recorded or seen the
//   Marker, rec and recChan all 0. Next is one step of four kinds. Transfer(i, a): node i sends
//   a <= bal[i] to Succ(i). Initiate: node 0, not recorded yet, starts the snapshot: it records
//   rec[0] := bal[0] and sends the Marker. RecvMoney(i): node i adds the Money at the head of
//   chan[i] to bal[i]; if it has recorded but not yet seen the Marker, it also adds the amount
//   to recChan[i]. RecvMarker(i): node i takes the Marker; if it has not recorded, it records
//   rec[i] := bal[i] and sends the Marker on; either way markerSeen[i] becomes true. A crashed
//   node simply takes no more steps. Safety(s, T): WF(s), conservation (Sum(bal) plus the money
//   on the three channels is T), and the snapshot theorem: once Complete (every node has
//   recorded and seen the Marker), Sum(rec) + Sum(recChan) == T. IsBehavior(b, T): the run
//   b: seq<State> starts in Init and each state follows from the one before by Next. Prove
//   BehaviorSafe: every state of every run is safe. Safety is not inductive, so you design the
//   invariant Inv (outside the frozen spec; the stub's `true` is a placeholder) and prove its
//   three obligations. InFlightAppend carries {:induction false}: Dafny's automatic induction
//   would otherwise make its recursive call for you.
//
// GUIDE
//   Entries R1–R4 and W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used. Each MILESTONE
//   has its own short comment.

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N

// The ring: node i sends to Succ(i).
function Succ(i: Node): Node
{
  if i + 1 == N then 0 else i + 1
}

// A message carries money or is the marker. pre is a ghost tag that no node reads: true when the
// sender had not recorded yet when it sent the money.
datatype Msg = Money(amt: nat, ghost pre: bool) | Marker

datatype State = State(
  bal: seq<nat>,          // bal[i]: the money node i holds
  chan: seq<seq<Msg>>,    // chan[i]: the FIFO channel into node i, head first
  recorded: seq<bool>,    // recorded[i]: node i has recorded its balance
  rec: seq<nat>,          // rec[i]: the balance node i recorded
  markerSeen: seq<bool>,  // markerSeen[i]: node i has received the marker from chan[i]
  recChan: seq<nat>)      // recChan[i]: the money node i recorded as in flight on chan[i]

ghost predicate WF(s: State)
{
  && |s.bal| == N && |s.chan| == N && |s.recorded| == N
  && |s.rec| == N && |s.markerSeen| == N && |s.recChan| == N
}

ghost function Sum(v: seq<nat>): int
{
  if |v| == 0 then 0 else v[0] + Sum(v[1..])
}

// The money carried by the messages of a channel.
ghost function InFlight(c: seq<Msg>): int
{
  if |c| == 0 then 0 else (if c[0].Money? then c[0].amt else 0) + InFlight(c[1..])
}

ghost predicate Init(s: State, T: int)
{
  && WF(s)
  && Sum(s.bal) == T
  && s.chan == [[], [], []]
  && s.recorded == [false, false, false]
  && s.rec == [0, 0, 0]
  && s.markerSeen == [false, false, false]
  && s.recChan == [0, 0, 0]
}

// Node i sends a of its money to Succ(i).
ghost predicate Transfer(s: State, s': State, i: Node, a: nat)
{
  && WF(s)
  && a <= s.bal[i]
  && s' == s.(bal := s.bal[i := s.bal[i] - a],
              chan := s.chan[Succ(i) := s.chan[Succ(i)] + [Money(a, !s.recorded[i])]])
}

// Node 0 starts the snapshot: it records its balance and sends the marker.
ghost predicate Initiate(s: State, s': State)
{
  && WF(s)
  && !s.recorded[0]
  && s' == s.(recorded := s.recorded[0 := true], rec := s.rec[0 := s.bal[0]],
              chan := s.chan[Succ(0) := s.chan[Succ(0)] + [Marker]])
}

// Node i takes money from the head of chan[i]. Between recording and the marker, it also
// records that money as in flight on chan[i].
ghost predicate RecvMoney(s: State, s': State, i: Node)
{
  && WF(s)
  && |s.chan[i]| > 0
  && s.chan[i][0].Money?
  && var a := s.chan[i][0].amt;
     s' == s.(bal := s.bal[i := s.bal[i] + a],
              chan := s.chan[i := s.chan[i][1..]],
              recChan := if s.recorded[i] && !s.markerSeen[i]
                         then s.recChan[i := s.recChan[i] + a] else s.recChan)
}

// Node i takes the marker from the head of chan[i]. If it has not recorded yet, it records its
// balance and sends the marker on.
ghost predicate RecvMarker(s: State, s': State, i: Node)
{
  && WF(s)
  && |s.chan[i]| > 0
  && s.chan[i][0] == Marker
  && if s.recorded[i] then
       s' == s.(chan := s.chan[i := s.chan[i][1..]], markerSeen := s.markerSeen[i := true])
     else
       s' == s.(recorded := s.recorded[i := true], rec := s.rec[i := s.bal[i]],
                chan := s.chan[i := s.chan[i][1..]][Succ(i) := s.chan[Succ(i)] + [Marker]],
                markerSeen := s.markerSeen[i := true])
}

ghost predicate Next(s: State, s': State)
{
  || (exists i: Node, a: nat :: Transfer(s, s', i, a))
  || Initiate(s, s')
  || (exists i: Node :: RecvMoney(s, s', i))
  || (exists i: Node :: RecvMarker(s, s', i))
}

// The snapshot is complete: every node has recorded and has received the marker.
ghost predicate Complete(s: State)
{
  && WF(s)
  && forall i: Node :: s.recorded[i] && s.markerSeen[i]
}

ghost predicate Safety(s: State, T: int)
{
  && WF(s)
  // conservation: the money held plus the money in flight is T
  && Sum(s.bal) + InFlight(s.chan[0]) + InFlight(s.chan[1]) + InFlight(s.chan[2]) == T
  // the snapshot: a complete snapshot records exactly T
  && (Complete(s) ==> Sum(s.rec) + Sum(s.recChan) == T)
}

ghost predicate IsBehavior(b: seq<State>, T: int)
{
  && |b| >= 1
  && Init(b[0], T)
  && (forall k :: 0 <= k < |b| - 1 ==> Next(b[k], b[k + 1]))
}
// END SPEC

/* SKELETON · BehaviorSafe
  Safety is not inductive: a node that receives money between recording and the Marker adds it
  to recChan, and Safety says nothing about which money in flight will be counted that way.
  Design Inv and prove the milestones below BehaviorSafe first.
  1. Inv's conjuncts, by role (the formulas are yours; H3 has one answer):
       WF(s), so every index is in range;
       conservation: Safety's first conjunct;
       how a node's two flags, recorded and markerSeen, relate;
       the shape of each channel chan[i]: what it may hold, and in which order, given whether
         its sender (the node before i) has recorded and whether i has seen the Marker. The
         spec has no function for the node before i: write one (e.g. Pred(i)), or state the
         conjunct by sender, for chan[Succ(i)]. Where
         the Marker is on the channel, name "the Marker at position k of c" with what lies on
         each side of it as a predicate P(c, k), and write `exists k: nat :: P(c, k)`. Read
         the tag pointwise, by index, not through slices such as c[..k];                      R3
       the snapshot account: an equation for T that holds in every state and becomes
         Sum(rec) + Sum(recChan) == T once the snapshot is complete. Which money still in
         flight must it count? (The ghost tag pre is there to tell.) Sum that with a function
         of your own, shaped like InFlight.
  2. SumThree and InFlightAppend (and the same append lemma for your own sum).            R1, R2
  3. InitInv: SumThree at bal.                                                                R1
  4. One lemma per kind of step. What a lemma needs depends on what its step changes: a step
     that appends to a channel (a Marker too) needs the append lemmas at that channel; a step
     that changes a balance needs SumThree at bal before and after; a receive needs no lemma
     for the channel it shortens (the head unfolds by itself). And each channel that holds the
     Marker after the step and changed in it needs a witness for its shape conjunct: where is
     the Marker now? Name its old position with :|. A channel the Marker has just left (it
     was the head) needs nothing: it is all money sent after recording.
                                                                          R1, R2, R3, R4, W1, W2
     Split on the node (if i == 0 {} else if i == 1 {} else {}) at the end of each lemma with
     a node parameter: every Succ(i), channel update and sum becomes concrete, which cuts the
     verifier's work two to three times.
  5. InvStep: split Next four ways and call the lemma of each step (H074's W1).
  6. InvSafe: once Complete, the in-flight part of your account is 0 on every channel (from
     the shape conjunct, by an induction like InFlightAppend's); then SumThree at rec and
     recChan.                                                                             R1, R2
  7. InvAt by induction on k, and BehaviorSafe as a forall statement (H074's W2).
  Checkpoints (measured on the solution, with step 1's conjuncts in that order; to try one,
  edit a copy and run tools/check-file <copy>).
  - The stub as given (Inv still `true`, empty bodies): eight errors, all "a postcondition could
    not be proved on this return path": one each at BehaviorSafe, SumThree and InFlightAppend,
    five at InvSafe (three at WF's lengths, one at conservation, one at the snapshot theorem).
    InitInv, the step lemmas, InvStep and InvAt already verify, because any lemma about `true`
    does: an empty milestone that passes is not done until Inv is.
  - BehaviorSafe empty: one such error at its opening brace, related location its ensures.
  - Without the conjunct relating a node's two flags: one postcondition error in
    RecvMoneyStep, at its last line, related location the snapshot-account conjunct.
  - Without the snapshot account: InvSafe fails at "if Complete(s) {", related location
    Safety's snapshot theorem. A missing call there (the lemma that a channel's in-flight part
    is 0, or SumThree at rec) gives the same error.
  - A missing witness in a step lemma: one postcondition error at the lemma's last line (the
    node split; in InitiateStep its opening brace), related location the shape conjunct. A
    wrong position: "assertion might not hold" once per failing conjunct of your marker
    predicate (k + 1 after a Transfer: two; k after a RecvMoney: three).
  - A missing InFlightAppend or SumThree call in a step lemma: the same postcondition error,
    related location the conservation conjunct. A missing append call for your own sum:
    related location the snapshot account. InitiateStep needs both append calls, although the
    Marker carries no money.
  - SumThree without its stepping stone, or InFlightAppend without its extensionality assert
    or without its recursive call: one postcondition error in that lemma.
  - The marker predicate written with slices (one tag on all of c[..k], the other on all of
    c[k + 1..]): "assertion might not hold" at RecvMoneyStep's witness assert, related location
    those slices.
  - InvAt without the call at k - 1: "a precondition for this call could not be proved" at the
    InvStep call, four times, once per conjunct of Inv after WF.
*/

// BEGIN SPEC
lemma BehaviorSafe(b: seq<State>, T: int)
  requires IsBehavior(b, T)
  ensures forall k :: 0 <= k < |b| ==> Safety(b[k], T)
// END SPEC
{
  forall k | 0 <= k < |b|
    ensures Safety(b[k], T)
  {
    InvAt(b, T, k);
    InvSafe(b[k], T);
  }
}

// MILESTONE (optional: change or delete)
// Sums. Sum unfolds about two levels by itself; the third needs a stepping stone (R1).
// InFlightAppend is an induction on c (R2). Keep {:induction false}: without it Dafny makes the
// recursive call for you, the lemma verifies with that call deleted, and R2 is never practiced.
lemma SumThree(v: seq<nat>)
  requires |v| == N
  ensures Sum(v) == v[0] + v[1] + v[2]
{
  // WHY: Sum(v) unfolds two levels by itself; mentioning Sum(v[1..][1..]) unfolds the third.
  assert Sum(v[1..][1..]) == v[2];
}

lemma {:induction false} InFlightAppend(c: seq<Msg>, m: Msg)
  ensures InFlight(c + [m]) == InFlight(c) + (if m.Money? then m.amt else 0)
{
  if |c| > 0 {
    // WHY: InFlight peels off the head; this says what is left of c + [m] after it.
    assert (c + [m])[1..] == c[1..] + [m];
    InFlightAppend(c[1..], m);
  }
}

// The money on channel c that was sent before its sender recorded: the money some node will
// still add to recChan.
ghost function PreInFlight(c: seq<Msg>): int
{
  if |c| == 0 then 0 else (if c[0].Money? && c[0].pre then c[0].amt else 0) + PreInFlight(c[1..])
}

lemma {:induction false} PreInFlightAppend(c: seq<Msg>, m: Msg)
  ensures PreInFlight(c + [m]) == PreInFlight(c) + (if m.Money? && m.pre then m.amt else 0)
{
  if |c| > 0 {
    assert (c + [m])[1..] == c[1..] + [m];
    PreInFlightAppend(c[1..], m);
  }
}

// Every message of c is money with the tag p.
ghost predicate AllMoney(c: seq<Msg>, p: bool)
{
  forall j :: 0 <= j < |c| ==> c[j].Money? && c[j].pre == p
}

lemma {:induction false} NoPre(c: seq<Msg>)
  requires AllMoney(c, false)
  ensures PreInFlight(c) == 0
{
  if |c| > 0 {
    NoPre(c[1..]);
  }
}

// The node before i: the sender on chan[i].
function Pred(i: Node): Node
{
  if i == 0 then N - 1 else i - 1
}

// The Marker is at position k of c, with pre money before it and !pre money after it.
ghost predicate MarkerAt(c: seq<Msg>, k: int)
{
  && 0 <= k < |c| && c[k] == Marker
  // WHY: pointwise, by index. With slices (AllMoney(c[..k], true)) the k - 1 witness after a
  // receive is not found.
  && forall j :: 0 <= j < |c| && j != k ==> c[j].Money? && c[j].pre == (j < k)
}

// The shape of a channel, from whether its sender has recorded and its receiver has seen the
// marker.
ghost predicate Shape(c: seq<Msg>, sent: bool, seen: bool)
{
  if !sent then !seen && AllMoney(c, true)
  else if seen then AllMoney(c, false)
  else exists k: nat :: MarkerAt(c, k)
}

// What the snapshot will count for node i: the recorded balance, or the balance now.
ghost function Snap(s: State, i: Node): nat
  requires WF(s)
{
  if s.recorded[i] then s.rec[i] else s.bal[i]
}

// MILESTONE (optional: change or delete; 8 other declarations use Inv)
// Inv: the inductive invariant you design (SKELETON step 1), with its first obligation.
ghost predicate Inv(s: State, T: int)
{
  && WF(s)
  && Sum(s.bal) + InFlight(s.chan[0]) + InFlight(s.chan[1]) + InFlight(s.chan[2]) == T
  && (forall i: Node :: s.markerSeen[i] ==> s.recorded[i])
  && (forall i: Node :: Shape(s.chan[i], s.recorded[Pred(i)], s.markerSeen[i]))
  && Snap(s, 0) + Snap(s, 1) + Snap(s, 2) + s.recChan[0] + s.recChan[1] + s.recChan[2]
     + PreInFlight(s.chan[0]) + PreInFlight(s.chan[1]) + PreInFlight(s.chan[2]) == T
}

lemma InitInv(s: State, T: int)
  requires Init(s, T)
  ensures Inv(s, T)
{
  SumThree(s.bal);
}

// MILESTONE (optional: change or delete)
// One lemma per kind of step, then the split of Next (SKELETON steps 4 and 5).
lemma TransferStep(s: State, s': State, i: Node, a: nat, T: int)
  requires Inv(s, T) && Transfer(s, s', i, a)
  ensures Inv(s', T)
{
  var m := Money(a, !s.recorded[i]);
  InFlightAppend(s.chan[Succ(i)], m);
  PreInFlightAppend(s.chan[Succ(i)], m);
  SumThree(s.bal);
  SumThree(s'.bal);
  if s.recorded[i] && !s.markerSeen[Succ(i)] {
    var k: nat :| MarkerAt(s.chan[Succ(i)], k);
    assert MarkerAt(s'.chan[Succ(i)], k);
  }
  // WHY: one case per node makes Succ(i), the updated channel and every sum concrete; it cuts
  // the verifier's work two to three times.
  if i == 0 {} else if i == 1 {} else {}
}

lemma InitiateStep(s: State, s': State, T: int)
  requires Inv(s, T) && Initiate(s, s')
  ensures Inv(s', T)
{
  InFlightAppend(s.chan[Succ(0)], Marker);
  PreInFlightAppend(s.chan[Succ(0)], Marker);
  assert MarkerAt(s'.chan[Succ(0)], |s.chan[Succ(0)]|);
}

lemma RecvMoneyStep(s: State, s': State, i: Node, T: int)
  requires Inv(s, T) && RecvMoney(s, s', i)
  ensures Inv(s', T)
{
  SumThree(s.bal);
  SumThree(s'.bal);
  if s.recorded[Pred(i)] && !s.markerSeen[i] {
    var k: nat :| MarkerAt(s.chan[i], k);
    assert MarkerAt(s'.chan[i], k - 1);
  }
  if i == 0 {} else if i == 1 {} else {}
}

lemma RecvMarkerStep(s: State, s': State, i: Node, T: int)
  requires Inv(s, T) && RecvMarker(s, s', i)
  ensures Inv(s', T)
{
  if !s.recorded[i] {
    InFlightAppend(s.chan[Succ(i)], Marker);
    PreInFlightAppend(s.chan[Succ(i)], Marker);
    assert MarkerAt(s'.chan[Succ(i)], |s.chan[Succ(i)]|);
  }
  if i == 0 {} else if i == 1 {} else {}
}

lemma InvStep(s: State, s': State, T: int)
  requires Inv(s, T) && Next(s, s')
  ensures Inv(s', T)
{
  if exists i: Node, a: nat :: Transfer(s, s', i, a) {
    var i: Node, a: nat :| Transfer(s, s', i, a);
    TransferStep(s, s', i, a, T);
  } else if Initiate(s, s') {
    InitiateStep(s, s', T);
  } else if exists i: Node :: RecvMoney(s, s', i) {
    var i: Node :| RecvMoney(s, s', i);
    RecvMoneyStep(s, s', i, T);
  } else {
    var i: Node :| RecvMarker(s, s', i);
    RecvMarkerStep(s, s', i, T);
  }
}

// MILESTONE (optional: change or delete)
lemma InvSafe(s: State, T: int)
  requires Inv(s, T)
  ensures Safety(s, T)
{
  if Complete(s) {
    NoPre(s.chan[0]);
    NoPre(s.chan[1]);
    NoPre(s.chan[2]);
    SumThree(s.rec);
    SumThree(s.recChan);
  }
}

// MILESTONE (optional: change or delete)
// Inv holds at every index of a run.
lemma InvAt(b: seq<State>, T: int, k: nat)
  requires IsBehavior(b, T) && k < |b|
  ensures Inv(b[k], T)
{
  if k == 0 {
    InitInv(b[0], T);
  } else {
    InvAt(b, T, k - 1);
    InvStep(b[k - 1], b[k], T);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start from conservation: it is inductive on its own once InFlightAppend and SumThree are
    called in each step (W1). The snapshot theorem needs more: an account of T that every step
    keeps, which becomes Sum(rec) + Sum(recChan) when the snapshot is complete. Money sent
    before its sender recorded (pre) is what some node will still add to recChan; FIFO is what
    keeps pre money ahead of the Marker and !pre money behind it (W2).
H2. Helpers: PreInFlight(c), shaped like InFlight but counting only Money with pre; its append
    lemma (R2) and NoPre (only !pre money ==> PreInFlight(c) == 0); Pred(i), the node before i;
    MarkerAt(c, k), pointwise; Shape(c, sent, seen); Snap(s, i), rec[i] once recorded, else
    bal[i]. Witnesses: appending money keeps k (R3); receiving money moves it to k - 1 (R4); a
    Marker just sent is at the old length |c|.
H3. MarkerAt(c, k):  0 <= k < |c| && c[k] == Marker
                     && forall j :: 0 <= j < |c| && j != k ==> c[j].Money? && c[j].pre == (j < k)
    Shape(c, sent, seen):  if !sent then !seen && AllMoney(c, true)
                           else if seen then AllMoney(c, false) else exists k: nat :: MarkerAt(c, k)
    Inv:  WF(s) && (conservation)
          && (forall i: Node :: s.markerSeen[i] ==> s.recorded[i])
          && (forall i: Node :: Shape(s.chan[i], s.recorded[Pred(i)], s.markerSeen[i]))
          && Snap(s, 0) + Snap(s, 1) + Snap(s, 2) + s.recChan[0] + s.recChan[1] + s.recChan[2]
             + PreInFlight(s.chan[0]) + PreInFlight(s.chan[1]) + PreInFlight(s.chan[2]) == T
    TransferStep, recorded sender, marker not seen:
      var k: nat :| MarkerAt(s.chan[Succ(i)], k); assert MarkerAt(s'.chan[Succ(i)], k);
*/
