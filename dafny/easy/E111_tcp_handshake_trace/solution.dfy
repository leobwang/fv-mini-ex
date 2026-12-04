// E111 | Three-way handshake trace | 2-3 min | state machine, trace, exists witness, datatype literal, set network, network protocols
// GOAL
//   TCP's three-way handshake (RFC 9293 §3.5, normal case only: no RST, no retransmission) as a
//   state machine. A State has two hosts, the client c and the server sv, and the network net.
//   A Host(st, rcv) has st, its connection state (Closed, Listen, SynSent, SynRcvd or
//   Established), and rcv, RCV.NXT: the next sequence number it expects from the peer (0 until
//   it has seen the peer's SYN). The initial sequence numbers are fixed: CLIENT_ISS = 100 and
//   SERVER_ISS = 300. A segment is Syn(sn), SynAck(sn, ack) or AckSeg(sn, ack), where sn is its
//   sequence number and ack its acknowledgment number. Channel model: SetNetwork. net is the
//   set of every segment ever sent; sending adds to it, receiving needs the segment in net and
//   never removes it (so segments may be lost, duplicated or reordered). Steps: Connect (the
//   client sends its SYN), and SrvSyn(m), CliSynAck(m), SrvAck(m), each receiving the segment m.
//   Next(s, s'): some step leads from s to s'. IsTrace(t): t[0] satisfies Init, and every two
//   consecutive states of t are one Next step apart. Return a trace whose last state has both
//   hosts Established.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Handshake
  1. Name the five states s0 … s4 with `var`, as datatype literals. s0 is Init's state, and
     each next state is the previous one after one step: Connect, SrvSyn, CliSynAck, SrvAck.
     Read each step's `s' == s.(…)` for the new field values. The segments are the classic
     picture: SYN seq 100, then SYN-ACK seq 300 ack 101, then ACK seq 101 ack 301. The network
     keeps every segment it carried, so net only grows.                                     R2
  2. Connect has no parameter: s0 to s1 needs nothing more.                                 R2
  3. The three receive steps hide an `exists m` inside Next: assert each one at its two
     states and the segment it receives.                                                    R1, W1
  4. Return the five states as a sequence literal.                                          R3
  Checkpoints. Without any one of the three step-3 asserts: one error, "a postcondition could
  not be proved on this return path", with the related location the `forall` inside IsTrace.
  A wrong field in a state (say rcv = 100 for the server in s2): "assertion might not hold" on
  the SrvSyn assert, with the related location the `s' == s.(…)` line of SrvSyn.
*/

// BEGIN SPEC
const CLIENT_ISS := 100
const SERVER_ISS := 300

datatype TcpState = Closed | Listen | SynSent | SynRcvd | Established
datatype Seg = Syn(sn: nat) | SynAck(sn: nat, ack: nat) | AckSeg(sn: nat, ack: nat)
datatype Host = Host(st: TcpState, rcv: nat)
datatype State = State(c: Host, sv: Host, net: set<Seg>)

ghost predicate Init(s: State) {
  s == State(Host(Closed, 0), Host(Listen, 0), {})
}

ghost predicate Connect(s: State, s': State) {
  s.c.st == Closed
  && s' == s.(c := s.c.(st := SynSent), net := s.net + {Syn(CLIENT_ISS)})
}

ghost predicate SrvSyn(s: State, s': State, m: Seg) {
  m in s.net && m.Syn? && s.sv.st == Listen
  && s' == s.(sv := Host(SynRcvd, m.sn + 1), net := s.net + {SynAck(SERVER_ISS, m.sn + 1)})
}

ghost predicate CliSynAck(s: State, s': State, m: Seg) {
  m in s.net && m.SynAck? && s.c.st == SynSent && m.ack == CLIENT_ISS + 1
  && s' == s.(c := Host(Established, m.sn + 1), net := s.net + {AckSeg(CLIENT_ISS + 1, m.sn + 1)})
}

ghost predicate SrvAck(s: State, s': State, m: Seg) {
  m in s.net && m.AckSeg? && s.sv.st == SynRcvd && m.sn == s.sv.rcv && m.ack == SERVER_ISS + 1
  && s' == s.(sv := s.sv.(st := Established))
}

ghost predicate Next(s: State, s': State) {
  || Connect(s, s')
  || (exists m :: SrvSyn(s, s', m))
  || (exists m :: CliSynAck(s, s', m))
  || (exists m :: SrvAck(s, s', m))
}

ghost predicate IsTrace(t: seq<State>) {
  |t| >= 1 && Init(t[0]) && forall k :: 0 <= k < |t| - 1 ==> Next(t[k], t[k + 1])
}

method Handshake() returns (t: seq<State>)
  ensures IsTrace(t) && t[|t| - 1].c.st == Established && t[|t| - 1].sv.st == Established
// END SPEC
{
  var s0 := State(Host(Closed, 0), Host(Listen, 0), {});
  var s1 := State(Host(SynSent, 0), Host(Listen, 0), {Syn(100)});
  var s2 := State(Host(SynSent, 0), Host(SynRcvd, 101), {Syn(100), SynAck(300, 101)});
  var s3 := State(Host(Established, 301), Host(SynRcvd, 101),
                  {Syn(100), SynAck(300, 101), AckSeg(101, 301)});
  var s4 := State(Host(Established, 301), Host(Established, 101),
                  {Syn(100), SynAck(300, 101), AckSeg(101, 301)});
  // WHY: Next hides an `exists m` for every receive step; the verifier never picks the segment.
  assert SrvSyn(s1, s2, Syn(100));
  assert CliSynAck(s2, s3, SynAck(300, 101));
  assert SrvAck(s3, s4, AckSeg(101, 301));
  t := [s0, s1, s2, s3, s4];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write the run down first: the client goes Closed, SynSent, Established; the server Listen,
    SynRcvd, Established; one host moves per step. The literals alone are not enough: each
    step that receives a segment needs its witness (R1).
H2. Five states s0 … s4 (R2). Connect is checked on the literals by itself (R2). Assert
    SrvSyn, CliSynAck and SrvAck, each at its two states and its segment, as in W1 (R1). Then
    t := [s0, s1, s2, s3, s4] (R3).
H3. var s2 := State(Host(SynSent, 0), Host(SynRcvd, 101), {Syn(100), SynAck(300, 101)});
    assert SrvSyn(s1, s2, Syn(100));  assert CliSynAck(s2, s3, SynAck(300, 101));
    assert SrvAck(s3, s4, AckSeg(101, 301));
*/
