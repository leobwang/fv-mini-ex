// M215 | Fence: SEND after READ sees the read data | 15-20 min | state machine with progress counters, given inductive invariant, induction on an index, {:induction false}, such-that on a step label, forall statement, witness run, rdma, InfiniBand RC, IBV_SEND_FENCE
// GOAL
//   The requester side of one RDMA queue pair (QP), InfiniBand RC transport only. Named subset:
//   QP states RESET, INIT, RTR, RTS, ERR (SQD/SQE omitted); ModifyQP edges RESET->INIT,
//   INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET and any->ERR; PostSend is legal only in
//   RTS, PostRecv in INIT, RTR or RTS. Here the QP is in RTS throughout, so no QP state appears.
//   Opcodes: RDMA READ and SEND only, with the fence flag (IBV_SEND_FENCE) on SENDs only. Not
//   modeled: posts in ERR being flushed, memory windows, zero-length requests, atomics,
//   completion errors. Memory words are ints, addressed by index.
//   Conf(sq, rmem, lmem0): the send queue sq holds work requests (WRs) in post order;
//   Read(raddr, laddr) copies remote word rmem[raddr] into local word laddr; Send(laddr, fence)
//   sends local word laddr, GATHERED (read from local memory) when the SEND is transmitted. rmem
//   never changes, lmem0 is the initial local memory, and WF(c) says every address is in range.
//   State(lmem, tx, done, sent): lmem is local memory, changed only by READ responses; sq[..tx]
//   has been transmitted; sq[..done] has completed (a READ completes when its response data lands
//   in lmem); sent[i] is the payload SEND i gathered. Channel: RC, in order: Transmit
//   sends sq[tx], strictly in post order; Complete completes sq[done], so READ responses land in
//   the order the READs were posted, each at any time after it was transmitted. RC retransmission
//   hides loss and duplication, so no Drop or Dup step exists, and nothing is reordered. A fenced
//   SEND may be transmitted only when no READ among sq[done..tx-1] is still outstanding. Init,
//   NextStep (one step with label Transmit or Complete), Next (some step) and IsTrace (a run from
//   Init) are the machine. LastRead(sq, i, a) is the index of the last Read into local word a
//   among sq[..i] (-1 if none); Val(c, i, a) is what word a holds once sq[..i] has completed;
//   NoReadInto(sq, a, lo, hi): no Read into a among sq[lo..hi-1]. Safe(c, s): a fenced SEND i in
//   sent carries rmem[sq[j].raddr], where j < i is the last Read into its laddr before i.
//   The inductive invariant Inv is given (lmem holds Val at done; a fenced payload equals Val at
//   its own index), and InitInv is already proved. Prove LastReadStable (LastRead does not change
//   over a stretch with no Read into a), InvStep (Inv and a Next step give Inv after it), InvSafe
//   (Inv gives Safe), and UnfencedSendsStale: on a 2-WR queue with no fence, some run sends the
//   stale initial value 0 instead of the read data 7. LastReadStable carries {:induction false},
//   so Dafny assumes no induction hypothesis for you: you call it on a shorter range yourself.
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
datatype WR = Read(raddr: nat, laddr: nat) | Send(laddr: nat, fence: bool)

datatype Conf = Conf(sq: seq<WR>, rmem: seq<int>, lmem0: seq<int>)

ghost predicate WF(c: Conf)
{
  forall k :: 0 <= k < |c.sq| ==>
    c.sq[k].laddr < |c.lmem0| && (c.sq[k].Read? ==> c.sq[k].raddr < |c.rmem|)
}

datatype State = State(lmem: seq<int>, tx: nat, done: nat, sent: map<nat, int>)

datatype Step = Transmit | Complete

ghost predicate Init(c: Conf, s: State)
{
  WF(c) && s == State(c.lmem0, 0, 0, map[])
}

ghost predicate NextStep(c: Conf, s: State, s': State, st: Step)
{
  // first line: addresses in range, so the lookups below are well defined
  && WF(c) && |s.lmem| == |c.lmem0|
  && match st
     case Transmit =>
       && s.tx < |c.sq|
       && (c.sq[s.tx].Send? && c.sq[s.tx].fence ==> forall k :: s.done <= k < s.tx ==> !c.sq[k].Read?)
       && s' == s.(tx := s.tx + 1,
                   sent := if c.sq[s.tx].Send? then s.sent[s.tx := s.lmem[c.sq[s.tx].laddr]] else s.sent)
     case Complete =>
       && s.done < s.tx <= |c.sq|
       && s' == s.(done := s.done + 1,
                   lmem := if c.sq[s.done].Read?
                           then s.lmem[c.sq[s.done].laddr := c.rmem[c.sq[s.done].raddr]]
                           else s.lmem)
}

ghost predicate Next(c: Conf, s: State, s': State)
{
  exists st :: NextStep(c, s, s', st)
}

ghost predicate IsTrace(c: Conf, t: seq<State>)
{
  0 < |t| && Init(c, t[0]) && forall k :: 0 <= k < |t| - 1 ==> Next(c, t[k], t[k + 1])
}

function LastRead(sq: seq<WR>, i: int, a: nat): int
  requires 0 <= i <= |sq|
  ensures -1 <= LastRead(sq, i, a) < i
  ensures LastRead(sq, i, a) >= 0 ==> sq[LastRead(sq, i, a)].Read? && sq[LastRead(sq, i, a)].laddr == a
{
  if i == 0 then -1
  else if sq[i - 1].Read? && sq[i - 1].laddr == a then i - 1
  else LastRead(sq, i - 1, a)
}

ghost function Val(c: Conf, i: int, a: nat): int
  requires WF(c) && 0 <= i <= |c.sq| && a < |c.lmem0|
{
  var j := LastRead(c.sq, i, a);
  if j < 0 then c.lmem0[a] else c.rmem[c.sq[j].raddr]
}

ghost predicate NoReadInto(sq: seq<WR>, a: nat, lo: int, hi: int)
  requires 0 <= lo <= hi <= |sq|
{
  forall k :: lo <= k < hi ==> !(sq[k].Read? && sq[k].laddr == a)
}

ghost predicate Inv(c: Conf, s: State)
{
  && WF(c) && |s.lmem| == |c.lmem0|
  && s.done <= s.tx <= |c.sq|
  && (forall a: nat :: a < |s.lmem| ==> s.lmem[a] == Val(c, s.done, a))
  && (forall i :: i in s.sent ==>
        i < s.tx && c.sq[i].Send? && (c.sq[i].fence ==> s.sent[i] == Val(c, i, c.sq[i].laddr)))
}

ghost predicate Safe(c: Conf, s: State)
  requires WF(c)
{
  forall i, j :: i in s.sent && 0 <= j < i < |c.sq| && c.sq[i].Send? && c.sq[i].fence
    && c.sq[j].Read? && c.sq[j].laddr == c.sq[i].laddr && NoReadInto(c.sq, c.sq[i].laddr, j + 1, i)
    ==> s.sent[i] == c.rmem[c.sq[j].raddr]
}

lemma InitInv(c: Conf, s: State)
  requires Init(c, s)
  ensures Inv(c, s)
{}
// END SPEC

/* SKELETON · LastReadStable
  1. Induction on hi. For lo == hi there is nothing to do. For lo < hi the recursive call on the
     range lo .. hi - 1 is the induction hypothesis.                                         R1
  2. LastRead(sq, hi, a) looks at position hi - 1 first. That position is not a Read into a
     (NoReadInto), so it falls back to LastRead(sq, hi - 1, a). The verifier does this one
     unfolding by itself: no further step.
  Checkpoints. The stub (empty body): "a postcondition could not be proved on this return path"
  at the `{`, related location ensures LastRead(sq, hi, a) == LastRead(sq, lo, a); one error.
  Without the recursive call (the `if lo < hi` kept): the same error, reported at the `if`.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
lemma {:induction false} LastReadStable(sq: seq<WR>, a: nat, lo: int, hi: int)
  requires 0 <= lo <= hi <= |sq| && NoReadInto(sq, a, lo, hi)
  ensures LastRead(sq, hi, a) == LastRead(sq, lo, a)
// END SPEC
{
  if lo < hi {
    LastReadStable(sq, a, lo, hi - 1);
  }
}

/* SKELETON · InvStep
  1. Name the step label of the Next step.                                               R2, W1
  2. Every case but one keeps Inv with no help: a Complete step (the lmem clause unfolds
     Val(c, done + 1, a) one level by itself), and a Transmit of a READ or an unfenced SEND.
  3. The fenced SEND: its payload is lmem[laddr], which Inv says is Val at done, but Inv' needs
     Val at its own index tx. The fence guard says no READ at all lies in done .. tx - 1, so one
     call of LastReadStable on that range links the two. Make the call only in this case: test
     the step label you named, not the state.                                            R1, W1
  Checkpoints. The stub (empty body): "a postcondition could not be proved on this return path",
  related locations ensures Inv(c, s') and the sent clause of Inv (forall i :: i in s.sent ==>);
  one error. The call made in every case, with no test: "a precondition for this call could not
  be proved" (related location NoReadInto's forall) and "index out of range" at c.sq[s.tx]; two
  errors. The test written on the state (s.tx < |c.sq| and a fenced SEND at s.tx) instead of on
  the label: only that precondition error, since a Complete step also passes the test.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
lemma InvStep(c: Conf, s: State, s': State)
  requires Inv(c, s) && Next(c, s, s')
  ensures Inv(c, s')
// END SPEC
{
  var st :| NextStep(c, s, s', st);
  // WHY: only a fenced SEND moves its payload's reference point from done to tx; the fence guard
  // (no READ outstanding in done .. tx - 1) is what makes Val the same at both.
  if st == Transmit && c.sq[s.tx].Send? && c.sq[s.tx].fence {
    LastReadStable(c.sq, c.sq[s.tx].laddr, s.done, s.tx);
  }
}

/* SKELETON · InvSafe
  1. Safe is a forall over i and j: prove it with a forall statement over i, j whose range
     (after |) is Safe's left side of ==> and whose ensures is its right side.               R3
  2. In its body, one call of LastReadStable on the range j + 1 .. i. LastRead(sq, j + 1, a) is
     j by one unfolding, which the verifier does by itself; Inv's sent clause then gives the
     payload.                                                                            R1, W2
  Checkpoints. The stub (empty body): "a postcondition could not be proved on this return path",
  related locations ensures Safe(c, s) and the forall of Safe; one error. The forall statement
  with an empty body: "possible violation of postcondition of forall statement" at its ensures;
  one error.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
lemma InvSafe(c: Conf, s: State)
  requires Inv(c, s)
  ensures Safe(c, s)
// END SPEC
{
  forall i, j | i in s.sent && 0 <= j < i < |c.sq| && c.sq[i].Send? && c.sq[i].fence
    && c.sq[j].Read? && c.sq[j].laddr == c.sq[i].laddr && NoReadInto(c.sq, c.sq[i].laddr, j + 1, i)
    ensures s.sent[i] == c.rmem[c.sq[j].raddr]
  {
    // WHY: LastRead(sq, j + 1, a) == j by one unfolding; this carries it up to i.
    LastReadStable(c.sq, c.sq[i].laddr, j + 1, i);
  }
}

/* SKELETON · UnfencedSendsStale
  1. Write the run down: three states s0 (Init), s1 (after Transmit of the READ) and s2 (after
     Transmit of the SEND, which gathers lmem[0] == 0 because the READ has not landed). Each
     state is a State(...) with every field given; sent of s2 is map[1 := 0].               R4
  2. Prove each link: assert NextStep at the label taken (Transmit), once per link.          R4
  3. Assert IsTrace at the list [s0, s1, s2]: that is the witness of the `exists`.          R4
  Checkpoints. The stub (empty body): "a postcondition could not be proved on this return path",
  related location the ensures; one error. Without one of the step-2 asserts: "assertion might
  not hold" at the IsTrace assert, related location the forall of IsTrace; one error. Asserting
  Next(c, s0, s1) instead of NextStep: "assertion might not hold" at that assert, related
  location exists st :: NextStep(c, s, s', st); one error for each link written that way.
  Without the IsTrace assert: the stub's error.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
function Unfenced(): Conf { Conf([Read(0, 0), Send(0, false)], [7], [0]) }

lemma UnfencedSendsStale()
  ensures exists t: seq<State> :: IsTrace(Unfenced(), t) && 1 in t[|t| - 1].sent && t[|t| - 1].sent[1] == 0
// END SPEC
{
  var c := Unfenced();
  var s0 := State([0], 0, 0, map[]);
  var s1 := State([0], 1, 0, map[]);
  var s2 := State([0], 2, 0, map[1 := 0]);
  // WHY: Next is an exists over labels; the verifier never invents the label Transmit.
  assert NextStep(c, s0, s1, Transmit);
  assert NextStep(c, s1, s2, Transmit);
  assert IsTrace(c, [s0, s1, s2]);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. LastReadStable is an induction on hi (R1). InvStep has one hard case, the fenced SEND
    transmit (W1); InvSafe is a forall statement (R3, W2); the witness is a run written out (R4).
H2. InvStep: name the label with `var st :|` (R2) and, only for a Transmit of a fenced SEND,
    call LastReadStable on done .. tx. InvSafe: call it on j + 1 .. i inside the forall.
    UnfencedSendsStale: two Transmit steps from Init, no Complete.
H3. if lo < hi { LastReadStable(sq, a, lo, hi - 1); }
    var st :| NextStep(c, s, s', st);
    if st == Transmit && c.sq[s.tx].Send? && c.sq[s.tx].fence {
      LastReadStable(c.sq, c.sq[s.tx].laddr, s.done, s.tx);
    }
    s2 := State([0], 2, 0, map[1 := 0]); assert NextStep(c, s1, s2, Transmit);
*/
