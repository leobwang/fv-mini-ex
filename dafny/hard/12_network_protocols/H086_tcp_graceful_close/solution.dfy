// H086 | FIN takes a sequence number: graceful close | 45-75 min | state machine, set network, inductive invariant design, sequence numbers, seq prefix, state-indexed invariant, forall statement, trigger, trace induction, milestones, network protocols
// GOAL
//   Graceful close of one TCP connection, reduced to the RFC 9293 §3.6 subset: both ends start
//   Established, both may close at once (simultaneous close), there is no RST (reset, the abortive
//   close), and TimeWait never expires (no 2·MSL timer; MSL is the maximum segment lifetime). The
//   two ends are the nodes 0 and 1 (Node); Peer(x) is the other one. D[x] is the byte stream node
//   x sends (no step changes D). Sequence numbers start at 0: a data segment Seg(x, k, v) carries
//   byte number k of D[x] with value v, and x's FIN segment (finish: "no more data from x") is
//   Fin(x, |D[x]|), so the FIN takes the number right after the last byte. rcvd[x] is what x has
//   received of its peer's stream, finRcvd[x] says x accepted the peer's FIN, and RcvNxt(s, x),
//   the next number x expects, is |rcvd[x]|, plus 1 once the FIN is in. An acknowledgement
//   Ack(x, a) says "x has everything numbered below a". st[x] is x's connection state (St;
//   OnClose, OnFin and OnAckOfFin are the RFC's arcs). Channel model: SetNetwork. net is the set
//   of every message ever sent; sending adds to it, receiving needs m in net and never removes it
//   (so messages may be lost, duplicated, reordered or delayed). Init: both Established, nothing
//   received, net empty, any streams D. Steps (x is the acting node): SendSeg(x, k) sends any byte
//   of D[x], again and in any order, until x sends its FIN; SendFin(x), from Established or
//   CloseWait; SendAck(x) sends Ack(x, RcvNxt(s, x)) at any time; RecvSeg(x, m) takes a peer's
//   segment from net only if m.sn == |rcvd[x]| and no FIN is in, and appends its byte; RecvFin(x,
//   m) takes the peer's FIN, from Established, FinWait1 or FinWait2, only if m.sn == |rcvd[x]|;
//   RecvAck(x, m) takes Ack(peer, |D[x]| + 1), the ack of x's own FIN, from FinWait1, Closing or
//   LastAck, and moves x on. Safety: a node that is Done (TimeWait or Closed) has delivered its
//   whole stream and its FIN to the peer, and has received the peer's whole stream and FIN. A
//   trace t (IsTrace) is a seq of states from Init with Next between neighbours. Prove TraceSafe:
//   every state of every trace is safe. Safety is not inductive: you design the inductive
//   invariant Inv (its body is the hole), with the milestones DirInv, InvInit (Init ==> Inv),
//   InvNext (Inv and a Next step ==> Inv after it), InvSafe (Inv ==> Safety) and InvAt. TraceSafe
//   is {:induction false}: Dafny's automatic induction is off, so the induction over the trace is
//   a call you write.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N := 2
type Node = i: int | 0 <= i < N

function Peer(x: Node): Node { 1 - x }

datatype St = Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait | Closed

datatype Msg = Seg(src: Node, sn: int, v: int) | Fin(src: Node, sn: int) | Ack(src: Node, an: int)

datatype State = State(D: seq<seq<int>>, st: seq<St>, rcvd: seq<seq<int>>, finRcvd: seq<bool>,
                       net: set<Msg>)

ghost predicate WF(s: State)
{
  |s.D| == N && |s.st| == N && |s.rcvd| == N && |s.finRcvd| == N
}

ghost function RcvNxt(s: State, x: Node): int
  requires WF(s)
{
  |s.rcvd[x]| + (if s.finRcvd[x] then 1 else 0)
}

// the application closes: x sends its FIN
function OnClose(st: St): St
{
  match st
  case Established => FinWait1
  case CloseWait => LastAck
  case _ => st
}

// x accepts the peer's FIN
function OnFin(st: St): St
{
  match st
  case Established => CloseWait
  case FinWait1 => Closing
  case FinWait2 => TimeWait
  case _ => st
}

// x receives the ack of its own FIN
function OnAckOfFin(st: St): St
{
  match st
  case FinWait1 => FinWait2
  case Closing => TimeWait
  case LastAck => Closed
  case _ => st
}

ghost predicate Init(s: State)
{
  && |s.D| == N
  && s.st == [Established, Established]
  && s.rcvd == [[], []]
  && s.finRcvd == [false, false]
  && s.net == {}
}

ghost predicate SendSeg(s: State, s': State, x: Node, k: int)
{
  && WF(s)
  && (s.st[x] == Established || s.st[x] == CloseWait)
  && 0 <= k < |s.D[x]|
  && s' == s.(net := s.net + {Seg(x, k, s.D[x][k])})
}

ghost predicate SendFin(s: State, s': State, x: Node)
{
  && WF(s)
  && (s.st[x] == Established || s.st[x] == CloseWait)
  && s' == s.(st := s.st[x := OnClose(s.st[x])], net := s.net + {Fin(x, |s.D[x]|)})
}

ghost predicate SendAck(s: State, s': State, x: Node)
{
  && WF(s)
  && s' == s.(net := s.net + {Ack(x, RcvNxt(s, x))})
}

ghost predicate RecvSeg(s: State, s': State, x: Node, m: Msg)
{
  && WF(s)
  && m in s.net && m.Seg? && m.src == Peer(x)
  && !s.finRcvd[x]
  && m.sn == |s.rcvd[x]|
  && s' == s.(rcvd := s.rcvd[x := s.rcvd[x] + [m.v]])
}

ghost predicate RecvFin(s: State, s': State, x: Node, m: Msg)
{
  && WF(s)
  && m in s.net && m.Fin? && m.src == Peer(x)
  && (s.st[x] == Established || s.st[x] == FinWait1 || s.st[x] == FinWait2)
  && m.sn == |s.rcvd[x]|
  && s' == s.(st := s.st[x := OnFin(s.st[x])], finRcvd := s.finRcvd[x := true])
}

ghost predicate RecvAck(s: State, s': State, x: Node, m: Msg)
{
  && WF(s)
  && m in s.net && m.Ack? && m.src == Peer(x)
  && (s.st[x] == FinWait1 || s.st[x] == Closing || s.st[x] == LastAck)
  && m.an == |s.D[x]| + 1
  && s' == s.(st := s.st[x := OnAckOfFin(s.st[x])])
}

ghost predicate Next(s: State, s': State)
{
  || (exists x: Node, k: int :: SendSeg(s, s', x, k))
  || (exists x: Node :: SendFin(s, s', x))
  || (exists x: Node :: SendAck(s, s', x))
  || (exists x: Node, m: Msg :: RecvSeg(s, s', x, m))
  || (exists x: Node, m: Msg :: RecvFin(s, s', x, m))
  || (exists x: Node, m: Msg :: RecvAck(s, s', x, m))
}

ghost predicate Done(st: St)
{
  st == TimeWait || st == Closed
}

ghost predicate Safety(s: State)
{
  && WF(s)
  && forall x: Node :: Done(s.st[x]) ==>
       && s.rcvd[Peer(x)] == s.D[x] && s.finRcvd[Peer(x)]
       && s.rcvd[x] == s.D[Peer(x)] && s.finRcvd[x]
}

ghost predicate IsTrace(t: seq<State>)
{
  |t| >= 1 && Init(t[0]) && forall k :: 0 <= k < |t| - 1 ==> Next(t[k], t[k + 1])
}
// END SPEC

/* SKELETON · Inv
  Inv is yours, and so is the milestone DirInv(s, x): the facts about ONE direction, x's bytes,
  FIN and the acks for them, on their way between x and y = Peer(x). Inv states DirInv for every
  node, so each fact is written once. Put one conjunct per line, so that an error's related
  location names the one that failed. Find them by counterexamples to induction (R1, R2): start
  from Safety's facts, run InvNext and InvSafe, and read each related location. Some step breaks
  that conjunct from a state your Inv allows but no run reaches; add the fact about the OLD
  state that rules it out, and repeat. The solution's roles (the formulas are yours; H3 has
  them):
    DirInv(s, x):
      1. a data segment from x in net tells the truth: its number is a position in D[x], and
         its value is the byte there;                                                      R2
      2. a FIN from x in net carries the number |D[x]|;                                     R2
      3. what y has received is a prefix of D[x];                                           R3
      4. once y has accepted x's FIN, y has received all of D[x];                           R3
      5. an ack from y in net is at most y's RcvNxt now: a stale copy of a number that only
         grows;                                                                             R2
    Inv:
      6. WF;
      7. DirInv for every node;                                                             R4
      8. a node in a state entered by accepting the peer's FIN, or reached from such a
         state, has finRcvd;                                                                R1
      9. a node in a state past the ack of its own FIN: the peer has accepted that FIN.     R1
  Every role holds at Init (nothing sent, nothing received), so InvInit needs no body.
  Checkpoints, with every other body from the solution. The first guess Inv = Safety(s), with
  empty InvNext and InvSafe: four errors in InvNext, "a postcondition could not be proved on
  this return path" at its `{`, related locations ensures Inv(s') and Safety's forall line.
  Without role 1: one error, "possible violation of postcondition of forall statement" at
  InvNext's forall statement for role 7, related location role 3. Without role 2: the same,
  related location role 4. Without role 5: the same error at the forall statement for role 9.
  Without role 3: three such errors, one at the forall statement for role 9 and two at
  InvSafe's. Without role 4: the two in InvSafe. Without role 8: two errors in InvSafe, one "a
  postcondition could not be proved on this return path" (related location Safety's forall
  line). Without role 9: three, one at InvNext's role 9 statement and two in InvSafe.
*/

ghost predicate Inv(s: State)
{
  && WF(s)
  && (forall x: Node :: DirInv(s, x))
  // WHY: CloseWait, Closing, LastAck, TimeWait and Closed are entered only by accepting the
  // peer's FIN (or from a state that already did).
  && (forall x: Node :: s.st[x] in {CloseWait, Closing, LastAck, TimeWait, Closed} ==> s.finRcvd[x])
  // WHY: FinWait2, TimeWait and Closed lie past the ack of x's own FIN, and that ack (number
  // |D[x]| + 1) exists only once the peer has accepted the FIN.
  && (forall x: Node :: s.st[x] in {FinWait2, TimeWait, Closed} ==> s.finRcvd[Peer(x)])
}

// MILESTONE (optional: change or delete)
ghost predicate DirInv(s: State, x: Node)
  requires WF(s)
{
  && (forall m :: m in s.net && m.Seg? && m.src == x ==> 0 <= m.sn < |s.D[x]| && m.v == s.D[x][m.sn])
  && (forall m :: m in s.net && m.Fin? && m.src == x ==> m.sn == |s.D[x]|)
  && s.rcvd[Peer(x)] <= s.D[x]
  && (s.finRcvd[Peer(x)] ==> |s.rcvd[Peer(x)]| == |s.D[x]|)
  // WHY: an ack is a stale copy of RcvNxt, which never decreases.
  && (forall m :: m in s.net && m.Ack? && m.src == Peer(x) ==> m.an <= RcvNxt(s, Peer(x)))
}

// MILESTONE (optional: change or delete)
lemma InvInit(s: State)
  requires Init(s)
  ensures Inv(s)
{
}

/* SKELETON · InvNext
  1. With a good Inv, the verifier handles each step's own facts: Next is in the requires, so it
     names the step's node and message by itself, with no `:|`.
  2. What it does not do is use role 7. A forall fact is used only at terms that match its
     trigger, and for `forall x: Node :: DirInv(s, x)` that is a term DirInv(s, x). The goal
     DirInv(s', x) is about s' only, so the fact never fires. (This work is the price of the
     DirInv milestone, not of the protocol: see cheatsheet Part 2.) For each conjunct of Inv that
     InvNext reports, prove it of s' in a forall statement over x: Node (with the conjunct's
     range, if any), and in its body mention the OLD state's DirInv at the same node.     R4, W1
     Asserting DirInv(s, 0) and DirInv(s, 1) instead, with no forall statement, runs out of
     resource.
  Checkpoints. Empty body: two errors, "a postcondition could not be proved on this return
  path" at the `{`, related locations role 7 and role 9. The forall statement for role 7 with
  an empty body: five errors, "possible violation of postcondition of forall statement" at it,
  related locations the five lines of DirInv. The one for role 9 with an empty body: one such
  error. The protocol's lesson, in a scratch copy of the solution: delete m.sn == |s.rcvd[x]|
  from RecvFin (accept a FIN at any number): one error at role 7's forall statement, related
  location role 4. Make RecvAck take Ack(peer, |D[x]|) (the FIN takes no number): one error at
  role 9's forall statement. Both are real bugs, not weak invariants (cheatsheet Traps).
*/

// MILESTONE (optional: change or delete)
lemma InvNext(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
  // WHY: the fact `forall x :: DirInv(s, x)` fires only on a term DirInv(s, x); the goals
  // mention s' only, so each forall statement mentions the old fact at its x.
  forall x: Node ensures DirInv(s', x) {
    assert DirInv(s, x);
  }
  forall x: Node | s'.st[x] in {FinWait2, TimeWait, Closed} ensures s'.finRcvd[Peer(x)] {
    assert DirInv(s, x);
  }
}

/* SKELETON · InvSafe
  1. Safety at a Done node x speaks of both directions: what Peer(x) received of D[x] (x's
     direction) and what x received of D[Peer(x)] (the peer's). The finRcvd parts are roles 8
     and 9 as they stand. For the streams, roles 3 and 4 give a prefix of full length, which
     the verifier turns into equality with no step (R3). Prove the two equalities for every
     Done node in a forall statement, and mention DirInv at both nodes in its body (R4).     R3, R4
  Checkpoints. Empty body: two errors, "a postcondition could not be proved on this return
  path", related locations ensures Safety(s) and Safety's forall line. DirInv mentioned at x
  only: one error, "possible violation of postcondition of forall statement", at the equality
  for x's own stream (rcvd[x]); at Peer(x) only: the same at the other equality.
*/

// MILESTONE (optional: change or delete)
lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
{
  forall x: Node | Done(s.st[x]) ensures s.rcvd[Peer(x)] == s.D[x] && s.rcvd[x] == s.D[Peer(x)] {
    assert DirInv(s, x);
    assert DirInv(s, Peer(x));
  }
}

/* SKELETON · TraceSafe
  1. Inv holds at every index of a trace: the milestone InvAt, by induction on k. For k > 0 the
     fact at k - 1 (a recursive call) and one InvNext step from t[k - 1] to t[k], which IsTrace
     links by Next. At k == 0 nothing is needed: Init unfolds into Inv by itself.            R5
  2. TraceSafe: one forall statement over the indices with ensures Safety(t[k]), whose body
     calls InvAt and InvSafe at k.                                                          R5
  Checkpoints, with the solution's Inv and milestones. Empty TraceSafe (the stub): one error,
  "a postcondition could not be proved on this return path", related location its ensures.
  Without the InvAt call: five errors (Dafny lists at most five per lemma), "a precondition for
  this call could not be proved" at the InvSafe call, related locations the parts of WF and
  role 7. Without the InvSafe call: two errors, "possible violation of postcondition of forall
  statement", related location Safety's forall line. InvAt without its recursive call: three
  errors, "a precondition for this call could not be proved" at the InvNext call, related
  locations roles 7, 8 and 9. InvAt without the InvNext call: two errors, "a postcondition
  could not be proved on this return path" at its `if`, related locations roles 7 and 9.
*/

// BEGIN SPEC
lemma {:induction false} TraceSafe(t: seq<State>)
  requires IsTrace(t)
  ensures forall k :: 0 <= k < |t| ==> Safety(t[k])
// END SPEC
{
  forall k | 0 <= k < |t| ensures Safety(t[k]) {
    InvAt(t, k);
    InvSafe(t[k]);
  }
}

// MILESTONE (optional: change or delete)
lemma InvAt(t: seq<State>, k: int)
  requires IsTrace(t) && 0 <= k < |t|
  ensures Inv(t[k])
{
  if k > 0 {
    InvAt(t, k - 1);
    InvNext(t[k - 1], t[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The work is Inv and DirInv (R1, R2, R3). The protocol's argument: x's FIN has the number
    |D[x]| and is accepted only at RcvNxt, so accepting it means all of D[x] has arrived; and
    its ack, |D[x]| + 1, can exist only after that, because an ack never exceeds the RcvNxt of
    the node that sent it. Then InvNext and InvSafe need forall statements that mention DirInv
    (R4, W1), and TraceSafe is an induction over the trace (R5).
H2. DirInv: one line per role 1–5; the message roles have the shape
    forall m :: m in s.net && m.Seg? && m.src == x ==> …  (and m.Fin?, and m.Ack? from Peer(x)).
    Inv: WF(s), forall x: Node :: DirInv(s, x), and two lines
    forall x: Node :: s.st[x] in {…} ==> ….  InvNext has two forall statements, for the conjuncts
    it reports (roles 7 and 9), each mentioning the old DirInv at its x (W1). InvAt has R5's shape.
H3. Role 1: 0 <= m.sn < |s.D[x]| && m.v == s.D[x][m.sn].  Role 2: m.sn == |s.D[x]|.
    Role 3: s.rcvd[Peer(x)] <= s.D[x].
    Role 4: s.finRcvd[Peer(x)] ==> |s.rcvd[Peer(x)]| == |s.D[x]|.
    Role 5: m.an <= RcvNxt(s, Peer(x)).
    Role 8: s.st[x] in {CloseWait, Closing, LastAck, TimeWait, Closed} ==> s.finRcvd[x].
    Role 9: s.st[x] in {FinWait2, TimeWait, Closed} ==> s.finRcvd[Peer(x)].
*/
