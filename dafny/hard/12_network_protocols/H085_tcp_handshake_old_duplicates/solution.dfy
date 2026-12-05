// H085 | Handshake rejects old duplicate SYNs | 60-90 min | state machine, set network, inductive invariant design, counterexample to induction, freshness, mode-guarded invariant, trigger, trace induction, forall statement, milestones, network protocols
// GOAL
//   TCP's three-way handshake over a network that keeps old segments, reduced to RFC 9293 §3.5's
//   rule for old duplicate SYNs and the RST rules of §3.10.7 it needs. A State has the client c,
//   the server sv and the network net. A Host(st, iss, irs) has its connection state st, iss (its
//   initial sequence number, ISN: the number its SYN carries) and irs (the peer's ISN, as
//   received). A segment is Syn(sn), SynAck(sn, ack), AckSeg(sn, ack) or Rst(sn): sn is its
//   sequence number and ack its acknowledgment number (the number the sender expects next). A
//   SYN (synchronize) opens a connection and carries the sender's ISN; a SynAck is the server's
//   SYN plus an ACK (acknowledgment) of the client's; an AckSeg acknowledges the server's SYN; an
//   RST (reset) tears down a half-open connection (one still in SynRcvd).
//   Channel model: SetNetwork. net is the set of every segment ever sent; sending adds to it,
//   receiving needs the segment in net and never removes it (so segments may be lost, duplicated,
//   reordered or delayed: a SYN of an abandoned attempt can arrive at any later time, an OLD
//   DUPLICATE). Init: client Closed, server Listen, all numbers 0, net empty. Client steps:
//   Connect(x) from Closed with a fresh ISN x > c.iss (the ISN clock only moves forward), sending
//   Syn(x); Abort from SynSent back to Closed (giving up; a retransmitted SYN is a duplicate, which
//   net already models). On a SynAck m in net while SynSent: CliAccept if m.ack == c.iss + 1 (it
//   answers this SYN): Established with irs := m.sn, sending AckSeg(c.iss + 1, m.sn + 1);
//   otherwise CliReject: it answers an old SYN, so send Rst(m.ack). CliClosedRst: a Closed client
//   answers any SynAck m with Rst(m.ack). Server steps: SrvSyn(m, y) in Listen on any Syn m:
//   SynRcvd with iss := y and irs := m.sn, sending SynAck(y, m.sn + 1). The server's ISN y is ANY
//   number: it may repeat, so only the RST rules protect the server. SrvAck(m) in SynRcvd on an
//   AckSeg with m.ack == sv.iss + 1: Established. SrvRst(m) in SynRcvd on a Rst with
//   m.sn == sv.irs + 1 (the number it expects next): back to Listen. Next is one step of any kind.
//   Safety: the two ends agree on one connection. A client in Established has the server in
//   SynRcvd or Established with sv.iss == c.irs and sv.irs == c.iss; a server in Established has
//   the client in Established. IsTrace(t): Init at t[0], and consecutive states one Next step
//   apart. Prove TraceSafe: every state of every trace is safe. Safety is not inductive: design
//   the inductive invariant Inv (its body is the hole). The milestones are InvInit (Init ==> Inv),
//   InvNext (Inv before a Next step ==> Inv after it), InvSafe (Inv ==> Safety) and InvAt (Inv at
//   every index of a trace). TraceSafe is marked {:induction false} so that Dafny tries no
//   induction of its own: the trace induction is yours.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two SKELETONs below (Inv, TraceSafe) give the order in which those entries are used; the
//   milestones InvInit, InvNext, InvSafe and InvAt are covered inside them.

// BEGIN SPEC
datatype TcpState = Closed | Listen | SynSent | SynRcvd | Established
datatype Seg = Syn(sn: nat) | SynAck(sn: nat, ack: nat) | AckSeg(sn: nat, ack: nat) | Rst(sn: nat)
datatype Host = Host(st: TcpState, iss: nat, irs: nat)
datatype State = State(c: Host, sv: Host, net: set<Seg>)

ghost predicate Init(s: State)
{
  s == State(Host(Closed, 0, 0), Host(Listen, 0, 0), {})
}

ghost predicate Connect(s: State, s': State, x: nat)
{
  && s.c.st == Closed
  && x > s.c.iss
  && s' == s.(c := Host(SynSent, x, 0), net := s.net + {Syn(x)})
}

ghost predicate Abort(s: State, s': State)
{
  && s.c.st == SynSent
  && s' == s.(c := s.c.(st := Closed))
}

ghost predicate CliAccept(s: State, s': State, m: Seg)
{
  && m in s.net
  && m.SynAck?
  && s.c.st == SynSent
  && m.ack == s.c.iss + 1
  && s' == s.(c := s.c.(st := Established, irs := m.sn),
              net := s.net + {AckSeg(s.c.iss + 1, m.sn + 1)})
}

ghost predicate CliReject(s: State, s': State, m: Seg)
{
  && m in s.net
  && m.SynAck?
  && s.c.st == SynSent
  && m.ack != s.c.iss + 1
  && s' == s.(net := s.net + {Rst(m.ack)})
}

ghost predicate CliClosedRst(s: State, s': State, m: Seg)
{
  && m in s.net
  && m.SynAck?
  && s.c.st == Closed
  && s' == s.(net := s.net + {Rst(m.ack)})
}

ghost predicate SrvSyn(s: State, s': State, m: Seg, y: nat)
{
  && m in s.net
  && m.Syn?
  && s.sv.st == Listen
  && s' == s.(sv := Host(SynRcvd, y, m.sn), net := s.net + {SynAck(y, m.sn + 1)})
}

ghost predicate SrvAck(s: State, s': State, m: Seg)
{
  && m in s.net
  && m.AckSeg?
  && s.sv.st == SynRcvd
  && m.ack == s.sv.iss + 1
  && s' == s.(sv := s.sv.(st := Established))
}

ghost predicate SrvRst(s: State, s': State, m: Seg)
{
  && m in s.net
  && m.Rst?
  && s.sv.st == SynRcvd
  && m.sn == s.sv.irs + 1
  && s' == s.(sv := s.sv.(st := Listen))
}

ghost predicate Next(s: State, s': State)
{
  || (exists x: nat :: Connect(s, s', x))
  || Abort(s, s')
  || (exists m: Seg :: CliAccept(s, s', m))
  || (exists m: Seg :: CliReject(s, s', m))
  || (exists m: Seg :: CliClosedRst(s, s', m))
  || (exists m: Seg, y: nat :: SrvSyn(s, s', m, y))
  || (exists m: Seg :: SrvAck(s, s', m))
  || (exists m: Seg :: SrvRst(s, s', m))
}

ghost predicate Safety(s: State)
{
  && (s.c.st == Established ==> s.sv.st in {SynRcvd, Established} && s.sv.iss == s.c.irs && s.sv.irs == s.c.iss)
  && (s.sv.st == Established ==> s.c.st == Established)
}

ghost predicate IsTrace(t: seq<State>)
{
  |t| >= 1 && Init(t[0]) && forall k :: 0 <= k < |t| - 1 ==> Next(t[k], t[k + 1])
}
// END SPEC

/* SKELETON · Inv
  Inv is yours. Write one conjunct per line with a comment naming its role, so that an error's
  related location points at the one that fails. Find the conjuncts by counterexamples to
  induction (R1): start from Safety's two facts, run InvNext, and read each error's related
  location. It names a conjunct that some step breaks from a state your Inv allows but no run
  reaches. Ask which step, and what fact about the old state rules that state out; add that
  fact as a new conjunct (it may need one of its own), and repeat. The solution has these roles
  (the bounds, the exceptions and the modes are yours to find; H3 gives the formulas):
    1. Safety's first fact;
    2. Safety's second fact;
    3. freshness of SYNs against the client's ISN clock;                                      R2
    4. freshness of SynAck acknowledgments against the same clock;                            R2
    5. freshness of RSTs, with one exception that depends on the client's mode;               R3
    6. what a SynAck answering the client's current SYN says about the server, in the modes
       where that still holds;                                                                 R3
    7. what an AckSeg says about the client.
  Write each message fact as a forall over the segment m with a test of its kind and fields,
  not with arithmetic inside a constructor (Traps). Each role holds at Init (nothing sent), and then
  InvInit, InvNext and InvSafe all verify with EMPTY bodies: the work is finding the roles.
  Checkpoints, with the milestones' bodies empty and TraceSafe from the solution. The first
  guess, Safety's two facts only: four errors in InvNext, "a postcondition could not be proved
  on this return path" at its `{`, three with related locations inside role 1 (one per part of
  its conclusion) and one at role 2. Without role 3: one such error, related location role 4.
  Without role 6: three, all inside role 1. Role 6 stated in every client mode: one, at role 6
  (CliClosedRst resets the server while the client is Closed).
*/

ghost predicate Inv(s: State)
{
  // 1. a client in Established has the server in its connection
  && (s.c.st == Established ==> s.sv.st in {SynRcvd, Established} && s.sv.iss == s.c.irs && s.sv.irs == s.c.iss)
  // 2. a server in Established has the client in Established
  && (s.sv.st == Established ==> s.c.st == Established)
  // 3. no SYN from the future
  && (forall m :: m in s.net && m.Syn? ==> m.sn <= s.c.iss)
  // 4. every SynAck acknowledges at most one past the client's ISN
  && (forall m :: m in s.net && m.SynAck? ==> m.ack <= s.c.iss + 1)
  // 5. every RST is at most the client's ISN, or a Closed client reset its own last attempt
  && (forall m :: m in s.net && m.Rst? ==> m.sn <= s.c.iss || (s.c.st == Closed && m.sn == s.c.iss + 1))
  // 6. a SynAck answering the current SYN says where the server is (unless the client is Closed)
  // WHY: without the Closed guard, CliClosedRst resets the server and breaks this conjunct.
  && (forall m :: m in s.net && m.SynAck? && m.ack == s.c.iss + 1 && s.c.st != Closed
        ==> s.sv.st in {SynRcvd, Established} && s.sv.iss == m.sn && s.sv.irs == s.c.iss)
  // 7. an AckSeg means the client is Established, and it acknowledges the client's irs
  && (forall m :: m in s.net && m.AckSeg? ==> s.c.st == Established && m.ack == s.c.irs + 1)
}

// MILESTONE (optional: change or delete)
lemma InvInit(s: State)
  requires Init(s)
  ensures Inv(s)
{
}

// MILESTONE (optional: change or delete)
lemma InvNext(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
}

// MILESTONE (optional: change or delete)
lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
{
}

/* SKELETON · TraceSafe
  1. Inv holds at every index of a trace: the milestone InvAt, by induction on k. When k > 0:
     InvAt at k - 1 (the induction hypothesis), then InvNext at the pair (t[k - 1], t[k]),
     which IsTrace links by Next. At k == 0, Init(t[0]) unfolds into Inv by itself.          R4
  2. TraceSafe's body: one forall statement over 0 <= k < |t| with ensures Safety(t[k]); in
     its body InvAt at k, then InvSafe at t[k].                                          R5, W1
  Checkpoints, with the solution's Inv and milestones. Empty TraceSafe body (the stub): "a
  postcondition could not be proved on this return path" at its `{`, related location its
  ensures. Without the InvAt call at k - 1: five errors (Dafny's limit per lemma), "a
  precondition for this call could not be proved" at the InvNext call, related locations
  conjuncts of Inv. Without the InvAt call in TraceSafe: the same five at the InvSafe call.
  Without the InvNext call, or without the InvSafe call: still verifies. Dafny never looks into
  a lemma's body at a call; here the verifier proves Inv(t[k]) from Inv(t[k - 1]) and
  Next(t[k - 1], t[k]) (or Safety(t[k]) from Inv(t[k])) on its own, the same automatic proof that
  lets the milestone verify with an empty body (W1). Keep the calls for an Inv whose step lemma
  needs a proof.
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
    // WHY: the induction hypothesis; IsTrace already gives Next(t[k - 1], t[k]).
    InvAt(t, k - 1);
    InvNext(t[k - 1], t[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The work is Inv (R1). Begin with Safety's two facts, run InvNext, and strengthen Inv at each
    counterexample to induction it reports. Numbers on the wire are bounded by the client's ISN
    clock (R2), with one exception while the client is Closed (R3). TraceSafe is the trace
    induction of R4 and R5, combined in W1.
H2. Why the roles of the Inv SKELETON suffice. The heart: the client's ISN only grows, so a SynAck
    that acknowledges c.iss + 1 can only answer the current SYN, and while the client is trying
    no RST carries c.iss + 1. So the server connection the client accepts is never reset, even
    when the server reuses an ISN. InvAt: if k > 0 { InvAt(t, k - 1); InvNext(t[k - 1], t[k]); }
H3. Role 3: forall m :: m in s.net && m.Syn? ==> m.sn <= s.c.iss
    Role 4: forall m :: m in s.net && m.SynAck? ==> m.ack <= s.c.iss + 1
    Role 5: forall m :: m in s.net && m.Rst? ==> m.sn <= s.c.iss || (s.c.st == Closed && m.sn == s.c.iss + 1)
    Role 6: forall m :: m in s.net && m.SynAck? && m.ack == s.c.iss + 1 && s.c.st != Closed
              ==> s.sv.st in {SynRcvd, Established} && s.sv.iss == m.sn && s.sv.irs == s.c.iss
    Role 7: forall m :: m in s.net && m.AckSeg? ==> s.c.st == Established && m.ack == s.c.irs + 1
    TraceSafe: forall k | 0 <= k < |t| ensures Safety(t[k]) { InvAt(t, k); InvSafe(t[k]); }
*/
