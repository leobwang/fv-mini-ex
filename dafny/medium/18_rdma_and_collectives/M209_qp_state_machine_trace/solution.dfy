// M209 | QP state machine: no send without RTR then RTS | 15-20 min | state machine as a fold over a seq, prefix induction, given inductive invariant, such-that, existential witness, seq extensionality, {:induction false}, rdma
// GOAL
//   One RDMA queue pair (QP), InfiniBand RC transport only, as a state machine over the verbs an
//   application issues. QP states: RESET, INIT, RTR (ready to receive), RTS (ready to send), ERR
//   (SQD/SQE omitted). A Verb is Modify(to) (ibv_modify_qp to state `to`), PostSend (post a send
//   work request) or PostRecv (post a receive buffer). Legal(from, to) lists the ModifyQP edges:
//   RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET and any->ERR.
//   Step(s, v) is the pair (next state, accepted?): a legal Modify moves the QP, an illegal one is
//   rejected and changes nothing; PostSend is accepted only in RTS, PostRecv only in INIT, RTR or
//   RTS, and neither changes the state. Run(trace) is the state after feeding the verbs of `trace`
//   to Step, first verb first, from RESET. Accepted(trace, i) says verb i was accepted in the
//   state Run(trace[..i]) that it met. Connected(trace, j, m, i) says: verb j was an accepted
//   Modify(Rtr), verb m (j < m < i) an accepted Modify(Rts), and no accepted Modify(Reset) or
//   Modify(Err) lies strictly between j and i (NoTeardown). Prove SendNeedsConnect: every accepted
//   PostSend at position i has such a j and m. The inductive invariant Inv(trace, n), about the
//   prefix trace[..n], is given: prove InvHolds (Inv holds for every prefix length n), then use it.
//   InvHolds carries {:induction false}, so Dafny assumes no induction hypothesis for you: you
//   call InvHolds on n - 1 yourself.
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
datatype QPState = Reset | Init | Rtr | Rts | Err

datatype Verb = Modify(to: QPState) | PostSend | PostRecv

predicate Legal(from: QPState, to: QPState)
{
  || (from == Reset && to == Init)
  || (from == Init && to == Init)
  || (from == Init && to == Rtr)
  || (from == Rtr && to == Rts)
  || (from == Rts && to == Rts)
  || to == Reset
  || to == Err
}

function Step(s: QPState, v: Verb): (QPState, bool)
{
  match v
  case Modify(t) => if Legal(s, t) then (t, true) else (s, false)
  case PostSend  => (s, s == Rts)
  case PostRecv  => (s, s == Init || s == Rtr || s == Rts)
}

function Run(trace: seq<Verb>): QPState
{
  if |trace| == 0 then Reset else Step(Run(trace[..|trace| - 1]), trace[|trace| - 1]).0
}

predicate Accepted(trace: seq<Verb>, i: int)
  requires 0 <= i < |trace|
{
  Step(Run(trace[..i]), trace[i]).1
}

predicate AcceptedModify(trace: seq<Verb>, k: int, to: QPState)
{
  0 <= k < |trace| && trace[k] == Modify(to) && Accepted(trace, k)
}

ghost predicate NoTeardown(trace: seq<Verb>, j: int, i: int)
{
  forall k :: j < k < i ==> !AcceptedModify(trace, k, Reset) && !AcceptedModify(trace, k, Err)
}

ghost predicate Connected(trace: seq<Verb>, j: int, m: int, i: int)
{
  0 <= j < m < i && AcceptedModify(trace, j, Rtr) && AcceptedModify(trace, m, Rts)
  && NoTeardown(trace, j, i)
}

// verb j was an accepted Modify(Rtr), not torn down before position n
ghost predicate RtrLive(trace: seq<Verb>, j: int, n: int)
{
  0 <= j < n && AcceptedModify(trace, j, Rtr) && NoTeardown(trace, j, n)
}

ghost predicate Inv(trace: seq<Verb>, n: int)
  requires 0 <= n <= |trace|
{
  && (Run(trace[..n]) == Rtr ==> exists j :: RtrLive(trace, j, n))
  && (Run(trace[..n]) == Rts ==> exists j, m :: Connected(trace, j, m, n))
}
// END SPEC

/* SKELETON · InvHolds
  1. Induction on n. For n == 0 there is nothing to do: Run(trace[..0]) is Reset, and Inv says
     nothing about Reset. For n > 0 the recursive call at n - 1 is the induction hypothesis:
     Inv(trace, n - 1).                                                                      R2
  2. Run(trace[..n]) is Step(Run(trace[..n - 1]), trace[n - 1]).0, but the verifier sees that
     only after one extensionality assert on the prefix.                                     R1
  3. Two separate (not nested) ifs, one per clause of Inv: state after n verbs RTR, then RTS.
     Inside each, split on the state before the last verb:
       RTR now, RTR before: name the j that the hypothesis gives, and assert RtrLive at n.
       RTR now, not RTR before: verb n - 1 itself is the accepted Modify(Rtr); it is the witness.
       RTS now, RTS before: name the j and m the hypothesis gives; assert Connected at n.
       RTS now, not RTS before: verb n - 1 is the Modify(Rts) and the state before was RTR;
         name the j of the RTR clause and use n - 1 as m.                               R3, R4, W1
     In each case the new verb n - 1 is not an accepted Modify(Reset) or Modify(Err): those
     would leave the QP in RESET or ERR. The verifier sees that by itself once you assert the
     predicate at n.
  Checkpoints. The stub (empty body): "a postcondition could not be proved on this return path"
  at InvHolds' `{`, related locations ensures Inv(trace, n) and the two `exists` lines of Inv;
  two errors. Without the R1 step: five errors (Dafny stops reporting at five), "assertion might
  not hold" at the witness asserts of the two "not before" cases and "cannot establish the
  existence of LHS values that satisfy the such-that predicate" at the `:|` of the last case.
  Without the recursive call: five errors shown (the limit), and more past it. All are in the
  three cases that use the hypothesis's witnesses: that `:|` error at each `:|` line, and
  "assertion might not hold" at the assert right after it, once per conjunct of the predicate.
  Which of these make the first five depends on small layout details (whether you name the old
  state in a local variable, for one): you may see only RTR-clause lines, or only RTS-clause
  lines. The `:|` error goes on "Note, no trigger was found for the such-that predicate ...":
  ignore the note here, the `exists` is simply not known yet. Without the witness assert in the
  "RTR now, not RTR before" case: one error, "a postcondition could not be proved on this return
  path", related location the RTR line of Inv.
*/

// BEGIN SPEC
lemma {:induction false} InvHolds(trace: seq<Verb>, n: int)
  requires 0 <= n <= |trace|
  ensures Inv(trace, n)
// END SPEC
{
  if n > 0 {
    InvHolds(trace, n - 1);
    // WHY: Run peels off the last verb; it unfolds on trace[..n] only after this step.
    assert trace[..n][..n - 1] == trace[..n - 1];
    var before := Run(trace[..n - 1]);
    if Run(trace[..n]) == Rtr {
      if before == Rtr {
        var j :| RtrLive(trace, j, n - 1);
        assert RtrLive(trace, j, n);
      } else {
        assert RtrLive(trace, n - 1, n);
      }
    }
    if Run(trace[..n]) == Rts {
      if before == Rts {
        // WHY: RTS -> RTS is not a fresh connect: keep the old j and m.
        var j, m :| Connected(trace, j, m, n - 1);
        assert Connected(trace, j, m, n);
      } else {
        var j :| RtrLive(trace, j, n - 1);
        assert Connected(trace, j, n - 1, n);
      }
    }
  }
}

/* SKELETON · SendNeedsConnect
  1. Use InvHolds at i.                                                                     W2
  2. Accepted(trace, i) for a PostSend unfolds to Run(trace[..i]) == Rts by itself, so the RTS
     clause of Inv is exactly the postcondition. No witness steps are needed here.
  Checkpoints. Without the call: "a postcondition could not be proved on this return path",
  related location ensures exists j, m :: Connected(trace, j, m, i); one error.
*/

// BEGIN SPEC
lemma SendNeedsConnect(trace: seq<Verb>, i: int)
  requires 0 <= i < |trace| && trace[i] == PostSend && Accepted(trace, i)
  ensures exists j, m :: Connected(trace, j, m, i)
// END SPEC
{
  InvHolds(trace, i);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. InvHolds is an induction on n (R2, W1): call InvHolds(trace, n - 1), unfold Run one verb
    (R1), then for each clause of Inv decide which state the QP was in before verb n - 1.
H2. Four cases (SKELETON step 3). Where the state did not change, take the old witnesses with
    `:|` (R3) and assert the predicate at n (R4). Where it changed, verb n - 1 is the new witness.
    SendNeedsConnect is one call (W2).
H3. if n > 0 {
      InvHolds(trace, n - 1);
      assert trace[..n][..n - 1] == trace[..n - 1];
      ... RTS now, RTR before:  var j :| RtrLive(trace, j, n - 1);
                                assert Connected(trace, j, n - 1, n);
    }
*/
