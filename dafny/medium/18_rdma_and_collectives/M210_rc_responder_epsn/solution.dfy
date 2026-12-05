// M210 | RC responder: in order, exactly once, one NAK per gap | 15-20 min | loop invariants over a ghost fold of the input prefix, seq extensionality, flag tied to history by in, bound invariant, pairwise-distinct invariant, existential invariant, {:isolate_assertions}, rdma, InfiniBand RC
// GOAL
//   The receiving side (responder) of one RDMA (remote direct memory access) queue pair (QP: a
//   send queue plus a receive queue), InfiniBand RC (reliable connected) transport only. QP
//   states are RESET, INIT (initialized), RTR (ready to receive), RTS (ready to send) and ERR
//   (error); SQD (send queue drained) and SQE (send queue error) are omitted. ModifyQP, the verb
//   that changes the state, has the edges RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS,
//   any->RESET and any->ERR. PostSend (queue a send request) is legal only in RTS, PostRecv
//   (queue a receive buffer) in INIT, RTR or RTS. Here the QP is in RTR or RTS throughout, and
//   every request is a one-packet SEND or RDMA WRITE. Not modeled: READ and atomics, posts in ERR
//   (flushed), memory windows, zero-length requests, RNR (receiver not ready) NAKs (negative
//   acknowledgements), ACK (acknowledgement) coalescing (a real responder ACKs only packets that
//   set the AckReq bit; here every accepted or duplicate packet gets its own Ack), and 24-bit PSN
//   wrap-around (PSNs are unbounded).
//   The requester sends payload sent[n] in the packet Pkt(n, sent[n]) with PSN (packet sequence
//   number) n. pkts lists the packets in the order they reach the responder: the fabric may drop
//   a packet (a PSN never shows up; corruption counts as a drop), duplicate it, or reorder
//   packets, and a retransmission is one more copy. The responder keeps the ePSN (expected PSN):
//   EPsn(pkts[..i]) is its value when packet i arrives, starting at 0 and growing by one exactly
//   when the arriving PSN equals it. KindAt(pkts, i) classifies packet i against that ePSN e
//   (ClassifyInt: Expected if psn == e, Duplicate if psn < e, Ahead if psn > e).
//   Write Responder: delivered is what the application receives, sent[..EPsn(pkts)] (in order,
//   each payload exactly once); replies has one Reply per packet: a Duplicate gets Ack(e - 1)
//   (the coalesced ACK of everything received), an Expected packet Ack(e), and an Ahead packet
//   NakSeq(e) (NAK sequence error: "resend from e") or Silent (no reply). The last two ensures
//   make the NAK unique per gap: every Ahead packet has a NakSeq(e) at or before it, and no two
//   NakSeq replies carry the same ePSN. EPsn, KindAt and ClassifyInt are ghost: specs,
//   invariants and asserts may use them, code may not. The method carries {:isolate_assertions}:
//   Dafny proves each invariant and postcondition in its own query, which keeps this proof
//   well within the resource limit; it changes nothing that is proved.
//
// GUIDE
//   Entries R1–R7, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Kind = Expected | Duplicate | Ahead

// How a packet's PSN t compares with the ePSN e.
ghost function ClassifyInt(t: int, e: int): Kind
{
  if t == e then Expected else if t < e then Duplicate else Ahead
}

datatype Pkt = Pkt(psn: nat, payload: int)

datatype Reply = Ack(psn: int) | NakSeq(epsn: nat) | Silent

// The responder's ePSN after the packets of pkts, from 0. Peels off the LAST packet.
ghost function EPsn(pkts: seq<Pkt>): nat
{
  if |pkts| == 0 then 0
  else if pkts[|pkts| - 1].psn == EPsn(pkts[..|pkts| - 1]) then EPsn(pkts[..|pkts| - 1]) + 1
  else EPsn(pkts[..|pkts| - 1])
}

// Packet i against the ePSN it met.
ghost function KindAt(pkts: seq<Pkt>, i: int): Kind
  requires 0 <= i < |pkts|
{
  ClassifyInt(pkts[i].psn, EPsn(pkts[..i]))
}
// END SPEC

/* SKELETON · Responder
  1. State: the ePSN e (start 0), a flag nakSent (start false), delivered and replies (start
     []). One loop: for i := 0 to |pkts|.                                                    R3
  2. Bookkeeping invariants:
       e is the ePSN of the prefix:        e == EPsn(pkts[..i])                              W1
       the responder never passes the requester:   e <= |sent|
       in order, exactly once so far:      delivered == sent[..e]
       one reply per packet so far:        |replies| == i
  3. One invariant per reply ensures: each of the four `forall i` clauses with the bound |pkts|
     replaced by i (rename its bound variable j), and the pairwise NAK clause as it stands
     (|replies| is i).                                                                  R3, R6
  4. Two invariants about NAKs, the heart of the proof. Write them in this order:
       every NakSeq in replies carries an ePSN at most e (a NAK of an older gap); this is the
       one to find:                                                                         R5
         invariant forall k :: 0 <= k < i && replies[k].NakSeq? ==> …
       nakSent says whether replies already holds a NAK for the current e (given):          R4
         invariant nakSent <==> NakSeq(e) in replies
  5. Body. First line: the extensionality step that unfolds EPsn(pkts[..i + 1]).            R1
     Then four cases on p := pkts[i], ONE if / else if / else chain (not separate ifs) that
     sets a reply r:
       p.psn < e    duplicate:  r := Ack(e - 1).
       p.psn == e   accept:     append p.payload to delivered, r := Ack(e), e := e + 1, and
                                clear nakSent (the gap is closed).
       p.psn > e and !nakSent:  r := NakSeq(e), set nakSent.
       otherwise:               r := Silent.
  6. After the chain: append r once, replies := replies + [r]. With steps 1–5 complete nothing
     else is needed here. Only while some step-3 invariant is still missing may the coverage
     invariant (the one with exists) also be reported "not maintained"; R7's two asserts make it
     independent of the others (snapshot ghost var r0 := replies before the append; after it,
     the old entries are unchanged for k < i, and replies[i] == r).                  optional R7
  7. After the loop: the R2 step turns facts about EPsn(pkts[..|pkts|]) into facts about
     EPsn(pkts).                                                                            R2
  Checkpoints (try them on a copy with tools/check-file <copy>). {:isolate_assertions} checks
  every goal on its own, so each failing goal is reported (no limit of five errors). The stub
  (empty body): ten errors, "a postcondition could not be proved on this return path" once per
  ensures (eight), and "out-parameter 'delivered' (and 'replies'), which is subject to
  definite-assignment rules, might be uninitialized at this return point". Steps 1–7 without
  the R1 step: one error, "this invariant could not be proved to be maintained by the loop", on
  e == EPsn(pkts[..i]). Without the R5 invariant: one error, the same message on the nakSent
  invariant. Without the R2 step: two errors, "a postcondition could not be proved on this
  return path", related locations ensures EPsn(pkts) <= |sent| and ensures delivered ==
  sent[..EPsn(pkts)]. Without the Duplicate invariant of step 3: two errors, the Duplicate
  postcondition and "this invariant could not be proved to be maintained by the loop" on the
  coverage invariant; add the optional R7 asserts and only the Duplicate postcondition is left.
  Writing delivered := sent[..EPsn(pkts)]; in the body: rejected before verification, "a call
  to a ghost function is allowed only in specification contexts".
*/

// BEGIN SPEC
method {:isolate_assertions} Responder(sent: seq<int>, pkts: seq<Pkt>)
    returns (delivered: seq<int>, replies: seq<Reply>)
  requires forall p :: p in pkts ==> p.psn < |sent| && p.payload == sent[p.psn]
  ensures EPsn(pkts) <= |sent|
  ensures delivered == sent[..EPsn(pkts)]
  ensures |replies| == |pkts|
  ensures forall i :: 0 <= i < |pkts| && KindAt(pkts, i) == Duplicate
            ==> replies[i] == Ack(EPsn(pkts[..i]) - 1)
  ensures forall i :: 0 <= i < |pkts| && KindAt(pkts, i) == Expected
            ==> replies[i] == Ack(EPsn(pkts[..i]))
  ensures forall i :: 0 <= i < |pkts| && KindAt(pkts, i) == Ahead
            ==> (replies[i] == NakSeq(EPsn(pkts[..i])) || replies[i] == Silent)
  ensures forall i :: 0 <= i < |pkts| && KindAt(pkts, i) == Ahead
            ==> exists k :: 0 <= k <= i && replies[k] == NakSeq(EPsn(pkts[..i]))
  ensures forall i, j :: 0 <= i < j < |replies| && replies[i].NakSeq? && replies[j].NakSeq?
            ==> replies[i].epsn != replies[j].epsn
// END SPEC
{
  var e := 0;
  var nakSent := false;
  delivered := [];
  replies := [];
  for i := 0 to |pkts|
    invariant e == EPsn(pkts[..i])
    invariant e <= |sent|
    invariant delivered == sent[..e]
    invariant |replies| == i
    invariant forall j :: 0 <= j < i && KindAt(pkts, j) == Duplicate
                ==> replies[j] == Ack(EPsn(pkts[..j]) - 1)
    invariant forall j :: 0 <= j < i && KindAt(pkts, j) == Expected
                ==> replies[j] == Ack(EPsn(pkts[..j]))
    invariant forall j :: 0 <= j < i && KindAt(pkts, j) == Ahead
                ==> (replies[j] == NakSeq(EPsn(pkts[..j])) || replies[j] == Silent)
    invariant forall j :: 0 <= j < i && KindAt(pkts, j) == Ahead
                ==> exists k :: 0 <= k <= j && replies[k] == NakSeq(EPsn(pkts[..j]))
    invariant forall j, k :: 0 <= j < k < |replies| && replies[j].NakSeq? && replies[k].NakSeq?
                ==> replies[j].epsn != replies[k].epsn
    // WHY: without this bound, clearing nakSent when e grows is unsound: an old NakSeq(e + 1)
    // could already be in replies.
    invariant forall k :: 0 <= k < i && replies[k].NakSeq? ==> replies[k].epsn <= e
    invariant nakSent <==> NakSeq(e) in replies
  {
    // WHY: EPsn peels off the last packet; it unfolds on pkts[..i + 1] only after this step.
    assert pkts[..i + 1][..i] == pkts[..i];
    var p := pkts[i];
    var r: Reply;
    if p.psn < e {
      r := Ack(e - 1);
    } else if p.psn == e {
      delivered := delivered + [p.payload];
      r := Ack(e);
      e := e + 1;
      nakSent := false;
    } else if !nakSent {
      r := NakSeq(e);
      nakSent := true;
    } else {
      r := Silent;
    }
    // WHY: one append for all four cases. Appending keeps the old entries, and with every
    // step-3 invariant present the verifier finds the coverage witnesses without R7's asserts.
    replies := replies + [r];
  }
  assert pkts[..|pkts|] == pkts;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep the ePSN in a variable e and prove e == EPsn(pkts[..i]) (W1). The replies come from
    four cases on pkts[i] against e. The real responder keeps a flag nakSent so that it NAKs
    only the first out-of-order packet of a gap, and clears it when the gap closes.
H2. Invariants: the bookkeeping (W1, R3), the five reply ensures with i for |pkts| (R3, R6), and
    the two NAK facts of step 4. The flag invariant (R4) is not maintained when e grows unless
    every NAK in replies is for an ePSN <= e (R5, the same shape as W2's first invariant). Body:
    the R1 step first. After the loop, R2.
H3. invariant forall k :: 0 <= k < i && replies[k].NakSeq? ==> replies[k].epsn <= e
    (body, first line: assert pkts[..i + 1][..i] == pkts[..i];
     after the loop:   assert pkts[..|pkts|] == pkts;)
*/
