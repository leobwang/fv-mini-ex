// M245 | Synchronous IPC endpoint (rendezvous) | 15-20 min | state machine, inductive invariant stronger than safety, distinct queue, sequence membership after slice and append, datatype with seq payloads, trace induction, forall statement, processes, IPC, seL4 endpoint
// GOAL
//   Three threads 0, 1, 2 exchange messages through one synchronous IPC endpoint, as in
//   seL4/L4: a sender waits until a receiver comes, and a receiver waits until a sender comes
//   (a rendezvous). St(th, ep) is the state. th[t] is thread t's state: Running(inbox)
//   (runnable; inbox is the message it got on its last Recv, or 0 after its own message was
//   taken), BlockedSend(msg) (waiting to send msg) or BlockedRecv (waiting to receive). ep is
//   the endpoint: Idle (nobody waits), SendQ(q) (the threads waiting to send, in arrival
//   order: q[0] is the head, served first) or RecvQ(q) (the threads waiting to receive). The
//   steps, each by a Running thread t, are each one atomic step under the kernel lock: nothing
//   else runs meanwhile. Send(t, m): if receivers wait, the head receiver gets m, becomes
//   Running(m) and leaves the queue (the endpoint is Idle once its queue empties), and t keeps
//   running; otherwise t becomes BlockedSend(m) and joins the tail of the send queue. Recv(t)
//   is symmetric: if senders wait, t becomes Running(the head sender's message, MsgOf), and the
//   head sender becomes Running(0) and leaves the queue; otherwise t becomes BlockedRecv and
//   joins the tail of the receive queue. The guards |q| > 0 and 0 <= q[0] < |s.th| only keep
//   the spec well-formed. Init: all three threads Running(0), the endpoint Idle. Next(s, s'): some step by some thread leads from s
//   to s'. IsTrace(tr): tr[0] satisfies Init and every two consecutive states of tr are one
//   Next step apart. Safety(s): there are three threads; every queued id is a thread 0..2; a
//   thread is BlockedSend exactly when it is in a send queue, and BlockedRecv exactly when it
//   is in a receive queue. (seL4 also keeps every queue nonempty, so that Idle means nobody
//   waits. That holds on every run here too, but Safety does not state it.) Prove Safe: every
//   state of every trace satisfies Safety. The steps do not keep Safety by itself, so you
//   write Inv, a stronger predicate that they do keep.
//   seL4's endpoint reduced to seL4_Send and seL4_Recv on one endpoint: no badges, no
//   Call/Reply, no non-blocking variants, no priorities (the queues are FIFO).
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Inv and Safe below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
// A thread: runnable (with its inbox), or blocked on the endpoint.
datatype TS = Running(inbox: int) | BlockedSend(msg: int) | BlockedRecv

// The endpoint: nobody waits, or a FIFO queue of waiting senders, or of waiting receivers.
datatype Ep = Idle | SendQ(q: seq<int>) | RecvQ(q: seq<int>)

// The whole state: the three threads and the one endpoint.
datatype St = St(th: seq<TS>, ep: Ep)

// The message a blocked sender carries.
ghost function MsgOf(x: TS): int
{
  if x.BlockedSend? then x.msg else 0
}

// Boot: every thread runs, nobody waits.
ghost predicate Init(s: St)
{
  s == St([Running(0), Running(0), Running(0)], Idle)
}

// Thread t sends m: to the head receiver if one waits, else t blocks at the tail.
ghost predicate Send(s: St, s': St, t: int, m: int)
{
  && 0 <= t < |s.th| && s.th[t].Running?
  && match s.ep
     case RecvQ(q) =>
       && |q| > 0 && 0 <= q[0] < |s.th|
       && s' == St(s.th[q[0] := Running(m)], if |q| == 1 then Idle else RecvQ(q[1..]))
     case SendQ(q) => s' == St(s.th[t := BlockedSend(m)], SendQ(q + [t]))
     case Idle => s' == St(s.th[t := BlockedSend(m)], SendQ([t]))
}

// Thread t receives: from the head sender if one waits, else t blocks at the tail.
ghost predicate Recv(s: St, s': St, t: int)
{
  && 0 <= t < |s.th| && s.th[t].Running?
  && match s.ep
     case SendQ(q) =>
       && |q| > 0 && 0 <= q[0] < |s.th|
       && s' == St(s.th[t := Running(MsgOf(s.th[q[0]]))][q[0] := Running(0)],
                   if |q| == 1 then Idle else SendQ(q[1..]))
     case RecvQ(q) => s' == St(s.th[t := BlockedRecv], RecvQ(q + [t]))
     case Idle => s' == St(s.th[t := BlockedRecv], RecvQ([t]))
}

// One step by some thread.
ghost predicate Next(s: St, s': St)
{
  || (exists t, m :: Send(s, s', t, m))
  || (exists t :: Recv(s, s', t))
}

// Blocked exactly when queued, on the matching side; only real threads are queued.
ghost predicate Safety(s: St)
{
  && |s.th| == 3
  && (!s.ep.Idle? ==> forall x :: x in s.ep.q ==> 0 <= x < 3)
  && (forall t :: 0 <= t < 3 ==> (s.th[t].BlockedSend? <==> s.ep.SendQ? && t in s.ep.q))
  && (forall t :: 0 <= t < 3 ==> (s.th[t].BlockedRecv? <==> s.ep.RecvQ? && t in s.ep.q))
}

// A run from boot: Init first, then one Next step between neighbours.
ghost predicate IsTrace(tr: seq<St>)
{
  |tr| > 0 && Init(tr[0]) && forall i :: 0 <= i < |tr| - 1 ==> Next(tr[i], tr[i + 1])
}
// END SPEC

/* SKELETON · Inv
  Yours to write: a predicate on one state that holds at Init, is kept by every Next step, and
  gives Safety. Safety alone is not kept. From a state with SendQ([0, 0]) and thread 0
  BlockedSend, Recv by thread 1 dequeues the head: thread 0 now runs, yet it is still in the
  send queue. No run reaches that state, but Safety does not say so. Inv's conjuncts:        R1
    1. Safety itself.
    2. One more fact, about the endpoint's queue when it is not Idle (HINTS H3). It must name
       q only under `!s.ep.Idle? ==>`: q exists only in SendQ and RecvQ.
  Dafny checks every step against Inv inside Safe's helper lemma below, so the checkpoints
  need that SKELETON done first.
  Checkpoints (on the solution). Inv left `true` (the stub's): 1 error, "a postcondition could
  not be proved on this return path" in Safe, related location Safe's ensures. Inv := Safety
  alone: 2 errors, the same message in the step lemma NextInv (at its `if`), related locations
  NextInv's ensures, Inv's Safety line, and Safety's BlockedSend line for one error and its
  BlockedRecv line for the other. Conjunct 2 without the Idle guard: 3 errors, "destructor 'q'
  can only be applied to datatype values constructed by 'SendQ' or 'RecvQ'" on that line, and
  the postconditions of NextInv and TraceInv.
  Try a checkpoint on a copy: tools/check-file <copy>
*/
ghost predicate Inv(s: St)
{
  && Safety(s)
  // WHY: the lesson. A dequeued head must not also wait further back in the queue.
  && (!s.ep.Idle? ==> forall i, j :: 0 <= i < j < |s.ep.q| ==> s.ep.q[i] != s.ep.q[j])
}

/* SKELETON · Safe
  1. A step lemma NextInv(s, s'), requires Inv(s) && Next(s, s'), ensures Inv(s'). Dafny opens
     Next's `exists` and Send's and Recv's `match` by itself, and membership after an append
     (q + [t]) needs no step. One fact about a dequeued tail q[1..] is missing (R2): write the
     lemma with an empty body first, read which line of Safety fails, and supply that fact for
     the endpoint's queue, under an `if` that makes q[1..] well-formed (the endpoint is not
     Idle and its queue is nonempty).                                                   R2, W1
  2. A helper lemma TraceInv(tr: seq<St>, k: nat), requires IsTrace(tr) && k < |tr|, ensures
     Inv(tr[k]): induction on k (nat, not int: nothing else rules out k < 0). For k > 0,
     TraceInv(tr, k - 1) is the induction hypothesis, and NextInv at the pair tr[k - 1], tr[k]
     (which IsTrace links by Next) moves it one step. For k == 0, Init gives Inv: no
     step.                                                                                  R3
  3. Safe's body: one forall statement over the indices of tr, calling TraceInv at each. Its
     body is one lemma call, so it needs no `ensures`; Inv(tr[i]) gives Safety(tr[i]) with no
     step.                                                                                  R4
  Checkpoints (on the solution). NextInv without its assert: 1 error, "a postcondition could
  not be proved on this return path" in NextInv, related locations NextInv's ensures, Inv's
  Safety line and Safety's "0 <= x < 3" line. TraceInv without the recursive call: 5 errors,
  "a precondition for this call could not be proved" at the NextInv call, one per conjunct of
  Inv (Safety's four lines count separately). TraceInv without the NextInv call: 1 error, the
  postcondition of TraceInv, related locations its ensures, Inv's Safety line and Safety's
  "0 <= x < 3" line. The empty Safe body (the stub): 1 error, the postcondition of Safe. The
  forall statement with an empty body: "Warning: Could not find a trigger for this
  quantifier" on the forall line (warnings fail the checker) and Safe's postcondition error;
  1 error.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

lemma NextInv(s: St, s': St)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
  if !s.ep.Idle? && |s.ep.q| > 0 {
    // WHY: Dafny does not link membership in the tail q[1..] to membership in q by itself.
    assert forall x :: x in s.ep.q[1..] ==> x in s.ep.q;
  }
}

lemma TraceInv(tr: seq<St>, k: nat)
  requires IsTrace(tr) && k < |tr|
  ensures Inv(tr[k])
{
  if k > 0 {
    TraceInv(tr, k - 1);
    // WHY: the step from tr[k - 1] to tr[k] keeps Inv: the step lemma, not automation.
    NextInv(tr[k - 1], tr[k]);
  }
}

// BEGIN SPEC
lemma Safe(tr: seq<St>)
  requires IsTrace(tr)
  ensures forall i :: 0 <= i < |tr| ==> Safety(tr[i])
// END SPEC
{
  forall i | 0 <= i < |tr| {
    TraceInv(tr, i);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Safety is not inductive: a Recv or Send dequeues the head, and the head starts running.
    Ask what must hold of the queue for the head not to be still queued afterwards (R1): that
    is Inv's extra conjunct. Safe is then a step lemma (R2), a trace induction (R3) and a
    forall statement (R4).
H2. Inv: Safety plus "no thread waits twice in the endpoint's queue". NextInv: one assert,
    membership in q[1..] implies membership in q (R2). TraceInv:
    `if k > 0 { TraceInv(tr, k - 1); NextInv(tr[k - 1], tr[k]); }`. Safe:
    `forall i | 0 <= i < |tr| { TraceInv(tr, i); }`.
H3. && (!s.ep.Idle? ==> forall i, j :: 0 <= i < j < |s.ep.q| ==> s.ep.q[i] != s.ep.q[j])
    In NextInv:  if !s.ep.Idle? && |s.ep.q| > 0 { assert forall x :: x in s.ep.q[1..] ==> x in s.ep.q; }
*/
