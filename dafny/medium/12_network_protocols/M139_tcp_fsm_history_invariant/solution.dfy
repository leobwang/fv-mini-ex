// M139 | TCP connection FSM keeps its history straight | 10-15 min | transition function, match on a pair, fold, ghost fields, strengthened invariant, generalized induction, helper lemma, network protocols
// GOAL
//   One TCP endpoint's connection state machine (FSM), RFC 9293 Figure 5 without RST, ABORT and
//   the SEND arc out of LISTEN. TCP opens a connection with SYN segments (synchronize) and closes
//   each direction with a FIN segment (finish); an ACK acknowledges a segment. The 11 states
//   (TcpState) and 9 events (Ev: the application's calls App…, segments received Rcv…, and the
//   end of the 2·MSL wait, twice the maximum segment lifetime) are frozen. AppOpenActive is an
//   active open (we connect: send our SYN); AppOpenPassive a passive open (we wait in Listen for
//   a peer's SYN). RcvSynAck is one segment carrying the peer's SYN and an ACK of our SYN;
//   RcvAckOfSyn a plain ACK of our SYN; RcvAckOfFin an ACK of our FIN. Step(s, e) follows the
//   figure's arc from s.st on e; a pair with no arc leaves s unchanged. Besides st, a State
//   carries five ghost history flags (proof-only: compiled code never reads them): synSent (we
//   sent our SYN), synAcked (the peer acknowledged it), finSent (we sent our FIN), finRcvd (we
//   received the peer's FIN), finAcked (the peer acknowledged our FIN). Each arc sets the flags
//   of what it does, and an open from Closed starts a new connection with every flag reset.
//   Run(s, evs) feeds the events to Step one at a time, first event first. Start is Closed with
//   no history. Safety: in Established the handshake finished and no FIN went either way; in
//   CloseWait the peer closed and we did not; in TimeWait both FINs went and ours was
//   acknowledged. Prove HistorySafe: Safety holds after every sequence of events from Start.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype TcpState = Closed | Listen | SynSent | SynRcvd | Established
                  | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait

datatype Ev = AppOpenActive | AppOpenPassive | AppClose
            | RcvSyn | RcvSynAck | RcvAckOfSyn | RcvFin | RcvAckOfFin | Timeout2MSL

datatype State = State(st: TcpState, ghost synSent: bool, ghost synAcked: bool,
                       ghost finSent: bool, ghost finRcvd: bool, ghost finAcked: bool)

const Start := State(Closed, false, false, false, false, false)

function Step(s: State, e: Ev): State
{
  match (s.st, e)
  case (Closed, AppOpenActive)  => State(SynSent, true, false, false, false, false)
  case (Closed, AppOpenPassive) => State(Listen, false, false, false, false, false)
  case (Listen, RcvSyn)         => s.(st := SynRcvd, synSent := true)
  case (Listen, AppClose)       => s.(st := Closed)
  case (SynSent, RcvSyn)        => s.(st := SynRcvd)
  case (SynSent, RcvSynAck)     => s.(st := Established, synAcked := true)
  case (SynSent, AppClose)      => s.(st := Closed)
  case (SynRcvd, RcvAckOfSyn)   => s.(st := Established, synAcked := true)
  case (SynRcvd, AppClose)      => s.(st := FinWait1, finSent := true)
  case (Established, AppClose)  => s.(st := FinWait1, finSent := true)
  case (Established, RcvFin)    => s.(st := CloseWait, finRcvd := true)
  case (FinWait1, RcvAckOfFin)  => s.(st := FinWait2, finAcked := true)
  case (FinWait1, RcvFin)       => s.(st := Closing, finRcvd := true)
  case (FinWait2, RcvFin)       => s.(st := TimeWait, finRcvd := true)
  case (Closing, RcvAckOfFin)   => s.(st := TimeWait, finAcked := true)
  case (CloseWait, AppClose)    => s.(st := LastAck, finSent := true)
  case (LastAck, RcvAckOfFin)   => s.(st := Closed, finAcked := true)
  case (TimeWait, Timeout2MSL)  => s.(st := Closed)
  case _                        => s
}

function Run(s: State, evs: seq<Ev>): State
  decreases |evs|
{
  if |evs| == 0 then s else Run(Step(s, evs[0]), evs[1..])
}

ghost predicate Safety(s: State)
{
  && (s.st == Established ==> s.synSent && s.synAcked && !s.finSent && !s.finRcvd)
  && (s.st == CloseWait ==> s.finRcvd && !s.finSent)
  && (s.st == TimeWait ==> s.finSent && s.finRcvd && s.finAcked)
}
// END SPEC

/* SKELETON · HistorySafe
  1. Safety alone is not kept by a Step: an arc INTO Established, CloseWait or TimeWait sets
     one flag at most, so its source state must already carry the rest. Write a ghost
     predicate of your own over one State: for each TcpState, the history facts true there.
     It holds Safety's three lines, the facts of the states that step into those, then of the
     states that step into these, back to Closed (which needs none: an open resets every
     flag). Read each arc of Step for the flags it sets and the ones it keeps.             R1, R2
  2. HistorySafe is about Start only, but Run takes the FIRST event and continues from the state
     after it. So state a helper lemma about every state your predicate holds of, not only
     Start: running any events keeps the predicate. Mark it {:induction false} and write the
     induction along the events yourself. The state you pass on does not get smaller; the
     event list does, so give the helper a measure on it.                                 R3, R4
  3. HistorySafe uses the helper at Start. Your predicate holds of Start, and it gives Safety, with
     no further steps.                                                                        W1
  Checkpoints. Empty HistorySafe (the stub): "a postcondition could not be proved on this return
  path" at HistorySafe's `{`, related locations ensures Safety(Run(Start, evs)) and a line of Safety
  (CloseWait, TimeWait); five errors (Dafny stops reporting at five). With step 1's predicate
  reduced to Safety's three lines: "a precondition for this call could not be proved" at the
  helper's recursive call, related locations the helper's requires and the Established and
  TimeWait lines of the predicate; five errors. A finished predicate without its Listen facts:
  the same error, related location the SynRcvd line (the state Listen steps into); two errors.
  The helper without its recursive call: five postcondition errors, reported at the `{` of the
  `if` that guards the call, related locations its ensures and lines of the predicate. Without
  step 2's measure: "cannot prove termination; try supplying a decreases clause" at the
  recursive call; one error. HistorySafe without the helper call: the stub's errors.
*/

ghost predicate Inv(s: State)
{
  // WHY: Listen --RcvSyn--> SynRcvd sets only synSent, so Listen must already have no FIN.
  && (s.st == Listen ==> !s.finSent && !s.finRcvd)
  && (s.st == SynSent ==> s.synSent && !s.finSent && !s.finRcvd)
  && (s.st == SynRcvd ==> s.synSent && !s.finSent && !s.finRcvd)
  && (s.st == Established ==> s.synSent && s.synAcked && !s.finSent && !s.finRcvd)
  && (s.st == FinWait1 ==> s.finSent)
  && (s.st == FinWait2 ==> s.finSent && s.finAcked)
  && (s.st == Closing ==> s.finSent && s.finRcvd)
  && (s.st == CloseWait ==> s.finRcvd && !s.finSent)
  && (s.st == TimeWait ==> s.finSent && s.finRcvd && s.finAcked)
}

// WHY: HistorySafe fixes the start state, but Run continues from Step(s, evs[0]); the induction
// hypothesis must cover every state with Inv, not only Start.
lemma {:induction false} InvRun(s: State, evs: seq<Ev>)
  requires Inv(s)
  ensures Inv(Run(s, evs))
  // WHY: the call passes Step(s, evs[0]) for s; the default measure (s, evs) compares s first.
  decreases |evs|
{
  if |evs| > 0 {
    InvRun(Step(s, evs[0]), evs[1..]);
  }
}

// BEGIN SPEC
lemma HistorySafe(evs: seq<Ev>)
  ensures Safety(Run(Start, evs))
// END SPEC
{
  InvRun(Start, evs);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Work backwards from Safety (R2, W1): for each arc into Established, CloseWait or TimeWait,
    the flags it does not set must already hold in its source state; repeat for those states.
    Then generalize from Start to any state with your facts (R3, R4).
H2. ghost predicate Inv(s: State), one line `s.st == X ==> facts` per state that needs any.
    lemma {:induction false} InvRun(s: State, evs: seq<Ev>) requires Inv(s)
    ensures Inv(Run(s, evs)) decreases |evs|, calling itself on the state after the first event
    and the rest of the events (W1_run has the same shape). HistorySafe calls InvRun at Start.
H3. Listen: !finSent && !finRcvd.  SynSent, SynRcvd: synSent && !finSent && !finRcvd.
    Established, CloseWait, TimeWait: Safety's lines.  FinWait1: finSent.
    FinWait2: finSent && finAcked.  Closing: finSent && finRcvd.  Closed, LastAck: nothing.
*/
