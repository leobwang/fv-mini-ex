// M212 | Send-queue completions with selective signaling | 10-15 min | nested loops, running max, filter over an index bound, seq extensionality, ghost spec functions, rdma, InfiniBand RC
// GOAL
//   The send queue (SQ) of one RDMA (remote direct memory access) queue pair (QP), InfiniBand RC
//   (Reliable Connection) transport only. Named subset, as in the whole topic (below, only "the QP
//   is in RTS" matters): QP states RESET, INIT (initialized), RTR (Ready To Receive), RTS (Ready
//   To Send), ERR (error), with SQD/SQE (send queue drained / send queue error) omitted; edges of
//   ModifyQP (the verb that changes the state) RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS,
//   RTS->RTS, any->RESET, any->ERR; PostSend (post a send work request) is legal only in RTS,
//   PostRecv (post a receive buffer) in INIT, RTR or RTS. Here the QP stays in RTS and only the
//   send side is modeled. Not modeled: state changes, posts in ERR being flushed, error
//   completions, memory windows, zero-length requests.
//   sq lists the posted send work requests (WRs) in post order. A WR's id is its index j in sq,
//   and sq[j].signaled says the application asked for a completion queue entry (CQE) for it
//   (IBV_SEND_SIGNALED); an unsignaled WR completes silently. Each WR is one packet, and a
//   coalesced RC ACK acknowledges every WR before it: an ack value a means "WRs 0 .. a-1 have
//   executed", so a <= |sq|. acks lists the ACKs in the order the requester receives them, over an
//   unreliable channel: an ACK may be dropped (it is missing), duplicated (it appears twice) or
//   reordered, so an ack may be stale (no larger than one seen before). MaxAck(acks) is the
//   largest ack (0 for none). SignaledIds(sq, a) is the increasing list of ids j < a with
//   sq[j].signaled.
//   Implement Complete: cq, the CQEs the requester generates (exactly the signaled WRs below the
//   largest ack, in post order: none lost, none spurious), and freed, the number of SQ slots the
//   application may reuse: every slot up to and including the last WR that got a CQE. freed can
//   lag MaxAck(acks), because the application learns of unsignaled WRs only through a later CQE.
//   SignaledIds and MaxAck are ghost functions: specs, invariants and asserts may use them,
//   code may not. The BANNED line below forbids the word function outside the spec regions, so
//   they cannot be pasted back in as compiled functions either; methods and lemmas are allowed.
// BANNED: function
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype WR = WR(signaled: bool)

// the ids j < a of signaled WRs, increasing (defined from the ids below a - 1)
ghost function SignaledIds(sq: seq<WR>, a: nat): seq<nat>
{
  if a == 0 then []
  else SignaledIds(sq, a - 1) + (if a - 1 < |sq| && sq[a - 1].signaled then [a - 1] else [])
}

// the largest ack, 0 for none (defined from all acks but the last)
ghost function MaxAck(acks: seq<nat>): nat
{
  if |acks| == 0 then 0
  else
    var m := MaxAck(acks[..|acks| - 1]);
    if acks[|acks| - 1] > m then acks[|acks| - 1] else m
}
// END SPEC

/* SKELETON · Complete
  1. Two locals: count, the largest ack seen so far (start 0), and cq (start []). One outer
     loop over the acks: for i := 0 to |acks|.                                                W1
  2. Three outer invariants:
       count is the largest of the acks already read:   count == MaxAck(acks[..i])           R2
       cq holds the CQEs for every WR below count:      cq == SignaledIds(sq, count)         R3
       every CQE so far is below count:                 forall k :: 0 <= k < |cq| ==> …      R4
  3. Outer body: first the R1 step on acks, with i for k. Then read a := acks[i]. Only if a
     is larger than count does anything happen (a stale or duplicate ACK changes nothing):
     emit the CQEs for [count, a), then set count to a.                                   R1, R2
  4. The emitting loop is an inner for loop from count to a. Its two invariants are the second
     and third outer ones with j for count; its body appends j to cq when sq[j] is signaled.
     The outer invariants at the inner loop's start are what its invariants need on entry.    W2
  5. After the outer loop the invariants hold at i = |acks|. MaxAck(acks[..|acks|]) is not
     MaxAck(acks) to the verifier until the R5 step. Then compute freed from cq (one line:
     look at the ensures), and the third invariant gives freed <= MaxAck(acks).               R5
  Checkpoints (try them on a copy with `tools/check-file <copy>`). The stub (empty body): five
  errors, "a postcondition could not be proved on this return path" once per ensures (related
  locations: the three ensures lines), and "out-parameter 'cq' (and 'freed'), which is subject
  to definite-assignment rules, might be uninitialized at this return point". Steps 1–5 without
  the R1 step: one error, "this invariant could not be proved to be maintained by the loop", on
  count == MaxAck(acks[..i]). Without the R5 step: two errors, "a postcondition could not be
  proved on this return path", related locations ensures cq == SignaledIds(sq, MaxAck(acks)) and
  ensures freed <= MaxAck(acks). Without the third outer invariant (step 2): two errors, that
  postcondition error on freed <= MaxAck(acks), and "this loop invariant could not be proved on
  entry" on the inner loop's bound invariant. Without the second outer invariant: the same
  pair, on ensures cq == SignaledIds(sq, MaxAck(acks)) and the inner cq == SignaledIds(sq, j).
  Without either inner invariant: one error, "this invariant could not be proved to be
  maintained by the loop", on the matching outer invariant. Without the `if a > count` test:
  one error, "lower bound must not exceed upper bound", at the inner `for`. Writing
  cq := SignaledIds(sq, MaxAck(acks)); in code: rejected before verification with one error, "a
  call to a ghost function is allowed only in specification contexts (consider declaring the
  function without the 'ghost' keyword)". Do not follow that suggestion: the spec regions are
  frozen, and a compiled copy of the function under another name is caught by BANNED: function.
*/

// BEGIN SPEC
method Complete(sq: seq<WR>, acks: seq<nat>) returns (cq: seq<nat>, freed: nat)
  requires forall k :: 0 <= k < |acks| ==> acks[k] <= |sq|
  ensures cq == SignaledIds(sq, MaxAck(acks))
  ensures freed == (if |cq| == 0 then 0 else cq[|cq| - 1] + 1)
  ensures freed <= MaxAck(acks)
// END SPEC
{
  var count := 0;
  cq := [];
  for i := 0 to |acks|
    invariant count == MaxAck(acks[..i])
    invariant cq == SignaledIds(sq, count)
    // WHY: without this, cq[|cq| - 1] + 1 <= MaxAck(acks) is unknown at the end: SignaledIds
    // never says its ids are below its bound. (A helper lemma saying so, called after the
    // loop, works too; Dafny proves it by its own induction.)
    invariant forall k :: 0 <= k < |cq| ==> cq[k] < count
  {
    // WHY: MaxAck(acks[..i + 1]) unfolds to MaxAck(acks[..i]) only after this extensionality step.
    assert acks[..i + 1][..i] == acks[..i];
    var a := acks[i];
    // WHY: a stale or duplicate ACK (a <= count) must not move count back; it also keeps
    // `for j := count to a` from failing with "lower bound must not exceed upper bound".
    if a > count {
      for j := count to a
        invariant cq == SignaledIds(sq, j)
        invariant forall k :: 0 <= k < |cq| ==> cq[k] < j
      {
        if sq[j].signaled { cq := cq + [j]; }
      }
      count := a;
    }
  }
  assert acks[..|acks|] == acks;
  freed := if |cq| == 0 then 0 else cq[|cq| - 1] + 1;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep the largest ack in a variable count (W1); a stale ack changes nothing. Each new ack
    a > count adds the CQEs for the WRs in [count, a), in an inner loop (W2).
H2. Outer invariants: count is MaxAck of the acks read so far (R2, with the R1 step first in
    the body), cq is SignaledIds up to count (R3), and every CQE is below count (R4). The inner
    loop has the last two with j for count. After the loop, the R5 step.
H3. invariant count == MaxAck(acks[..i])
    invariant cq == SignaledIds(sq, count)
    invariant forall k :: 0 <= k < |cq| ==> cq[k] < count
    (body: assert acks[..i + 1][..i] == acks[..i];  after: assert acks[..|acks|] == acks;)
*/
