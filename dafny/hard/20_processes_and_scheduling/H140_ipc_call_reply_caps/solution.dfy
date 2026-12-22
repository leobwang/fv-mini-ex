// H140 | IPC Call/ReplyRecv with one-shot reply capabilities | 45-90 min | state machine, inductive invariant design, one-shot capability, sequence membership witness, sequence update, two-phase atomic step, intermediate state, such-that, forall statement, trace induction, milestones, processes, IPC, seL4 endpoint
// GOAL
//   Synchronous IPC with replies, as in seL4: two clients, threads 0 and 1, call a server,
//   thread 2 (SERVER), through one endpoint, and the server answers each call through a
//   one-shot reply capability. St(th, ep, caps) is the state. th[t] is thread t's state:
//   Running(inbox) (runnable; inbox is the last message it received), BlockedSend(msg) or
//   BlockedCall(msg) (waiting in the endpoint to send msg, with no reply wanted or with one),
//   BlockedReply (its call was received; it waits for the answer) or BlockedRecv (waiting to
//   receive). ep is the endpoint: Idle (nobody waits), SendQ(q) (the waiting senders and
//   callers in arrival order, q[0] served first) or RecvQ(q) (the waiting receivers). caps
//   holds the server's three capability slots, each NullCap (empty) or ReplyCap(t), the right
//   to answer thread t once. Slot CALLER (0) is the caller slot, where the kernel puts the
//   reply cap of a call the server receives; slots 1 and 2 are where the server may keep one
//   for a later answer. Each step is one atomic step under the kernel lock: nothing else runs
//   meanwhile. A Running client c may Send(c, m) or Call(c, m): if the server waits in RecvQ,
//   it gets m and runs, and a caller c becomes BlockedReply with ReplyCap(c) in the caller slot
//   (a sender c keeps running); otherwise c joins the tail of SendQ. The Running server may
//   ReplyRecv(r), one step in two halves: AfterReply(s, CALLER, r) answers r through the caller
//   slot (the thread named there runs with inbox r, and the slot empties: the cap is used up),
//   then Receive takes the head of SendQ (the server runs with the message the head carries,
//   MsgOf; a caller becomes BlockedReply with its cap in the caller slot; a sender runs again
//   with inbox 0) or, with nobody waiting, blocks the server in RecvQ. SaveCaller(k) moves the
//   caller slot's content into an empty slot k (1 or 2), and Reply(k, r) answers through any
//   slot k without receiving. The guards on queue heads and indices only keep the spec
//   well-formed. Init: every thread Running(0), the endpoint Idle, every slot NullCap.
//   Next(s, s'): some step leads from s to s'. IsTrace(tr): tr[0] satisfies Init and neighbours
//   are one Next step apart. Safety(s), lines S1-S6 (marked at the line ends): three threads
//   and three slots; the server is BlockedRecv exactly when it is in a RecvQ; a client is never
//   BlockedRecv, and is BlockedSend or BlockedCall exactly when it is in a SendQ (so each
//   client is in exactly one place: running, queued, or waiting for an answer); every reply cap
//   names a client that is BlockedReply (an answer only wakes a thread waiting for it); and
//   every BlockedReply thread is named by a reply cap (no caller waits for an answer that
//   cannot come). (On every run a queue is also nonempty, a send queue holds only clients, and
//   a receive queue only the server; Safety does not state these.) Prove Safe: every state of
//   every trace satisfies Safety. Safety is not inductive: you design the inductive invariant
//   Inv (its body is the hole), with the milestones. The subset: non-MCS seL4's seL4_Send,
//   seL4_Call, seL4_ReplyRecv, seL4_CNode_SaveCaller and a send on a saved reply cap, on one
//   endpoint; no badges, no seL4_Recv alone, no non-blocking variants, no priorities (the
//   queues are FIFO), no cap deletion or revocation.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// The server's thread id; the clients are threads 0 and 1.
const SERVER: int := 2

// The caller slot: the server's capability slot that receives the reply cap of a call.
const CALLER: int := 0

// A thread: runnable (with the last message it received), or blocked.
datatype TS =
  | Running(inbox: int) | BlockedSend(msg: int) | BlockedCall(msg: int) | BlockedReply | BlockedRecv

// The endpoint: nobody waits, or a FIFO queue of senders and callers, or of receivers.
datatype Ep = Idle | SendQ(q: seq<int>) | RecvQ(q: seq<int>)

// A capability slot: empty, or the right to answer thread tcb once.
datatype Cap = NullCap | ReplyCap(tcb: int)

// The whole state: the three threads, the endpoint, the server's three capability slots.
datatype St = St(th: seq<TS>, ep: Ep, caps: seq<Cap>)

// The message a queued sender or caller carries.
ghost function MsgOf(x: TS): int
{
  if x.BlockedSend? || x.BlockedCall? then x.msg else 0
}

// Boot: every thread runs, nobody waits, no reply caps.
ghost predicate Init(s: St)
{
  s == St([Running(0), Running(0), Running(0)], Idle, [NullCap, NullCap, NullCap])
}

// Client c sends m, wanting no answer: to the waiting receiver, else c queues.
ghost predicate Send(s: St, s': St, c: int, m: int)
{
  && 0 <= c < SERVER < |s.th| && s.th[c].Running?
  && match s.ep
     case RecvQ(q) =>
       && |q| > 0 && 0 <= q[0] < |s.th|
       && s' == s.(th := s.th[q[0] := Running(m)], ep := if |q| == 1 then Idle else RecvQ(q[1..]))
     case SendQ(q) => s' == s.(th := s.th[c := BlockedSend(m)], ep := SendQ(q + [c]))
     case Idle => s' == s.(th := s.th[c := BlockedSend(m)], ep := SendQ([c]))
}

// Client c calls with m: the waiting receiver runs with m and gets c's reply cap in the caller
// slot, and c waits for the answer; else c queues.
ghost predicate Call(s: St, s': St, c: int, m: int)
{
  && 0 <= c < SERVER < |s.th| && s.th[c].Running? && CALLER < |s.caps|
  && match s.ep
     case RecvQ(q) =>
       && |q| > 0 && 0 <= q[0] < |s.th|
       && s' == St(s.th[c := BlockedReply][q[0] := Running(m)],
                   if |q| == 1 then Idle else RecvQ(q[1..]), s.caps[CALLER := ReplyCap(c)])
     case SendQ(q) => s' == s.(th := s.th[c := BlockedCall(m)], ep := SendQ(q + [c]))
     case Idle => s' == s.(th := s.th[c := BlockedCall(m)], ep := SendQ([c]))
}

// Answer r through slot k: the thread named there runs with inbox r; the slot empties.
ghost function AfterReply(s: St, k: int, r: int): St
  requires 0 <= k < |s.caps|
{
  if s.caps[k].ReplyCap? && 0 <= s.caps[k].tcb < |s.th|
  then St(s.th[s.caps[k].tcb := Running(r)], s.ep, s.caps[k := NullCap])
  else s.(caps := s.caps[k := NullCap])
}

// The server receives: from the head of the send queue, else it waits in the receive queue.
ghost predicate Receive(s: St, s': St)
{
  && SERVER < |s.th| && CALLER < |s.caps|
  && match s.ep
     case SendQ(q) =>
       && |q| > 0 && 0 <= q[0] < |s.th|
       && var ep' := if |q| == 1 then Idle else SendQ(q[1..]);
          if s.th[q[0]].BlockedCall? then
            s' == St(s.th[SERVER := Running(MsgOf(s.th[q[0]]))][q[0] := BlockedReply], ep',
                     s.caps[CALLER := ReplyCap(q[0])])
          else
            s' == St(s.th[SERVER := Running(MsgOf(s.th[q[0]]))][q[0] := Running(0)], ep', s.caps)
     case RecvQ(q) => s' == s.(th := s.th[SERVER := BlockedRecv], ep := RecvQ(q + [SERVER]))
     case Idle => s' == s.(th := s.th[SERVER := BlockedRecv], ep := RecvQ([SERVER]))
}

// The server answers r through the caller slot, then receives: one atomic step.
ghost predicate ReplyRecv(s: St, s': St, r: int)
{
  && SERVER < |s.th| && s.th[SERVER].Running? && CALLER < |s.caps|
  && Receive(AfterReply(s, CALLER, r), s')
}

// The server moves the caller slot's content into the empty slot k, to answer later.
ghost predicate SaveCaller(s: St, s': St, k: int)
{
  && SERVER < |s.th| && s.th[SERVER].Running?
  && CALLER < k < |s.caps| && s.caps[k] == NullCap
  && s' == s.(caps := s.caps[k := s.caps[CALLER]][CALLER := NullCap])
}

// The server answers r through slot k and keeps running.
ghost predicate Reply(s: St, s': St, k: int, r: int)
{
  && SERVER < |s.th| && s.th[SERVER].Running?
  && 0 <= k < |s.caps|
  && s' == AfterReply(s, k, r)
}

// One step by some thread.
ghost predicate Next(s: St, s': St)
{
  || (exists c, m :: Send(s, s', c, m))
  || (exists c, m :: Call(s, s', c, m))
  || (exists r :: ReplyRecv(s, s', r))
  || (exists k :: SaveCaller(s, s', k))
  || (exists k, r :: Reply(s, s', k, r))
}

// Everyone is where their state says (S1-S4); answers go only to waiting callers (S5), and
// every waiting caller can be answered (S6).
ghost predicate Safety(s: St)
{
  && |s.th| == 3 && |s.caps| == 3                                              // S1
  && (s.th[SERVER].BlockedRecv? <==> s.ep.RecvQ? && SERVER in s.ep.q)          // S2
  && (forall c :: 0 <= c < SERVER ==> !s.th[c].BlockedRecv?)                   // S3
  && (forall c :: 0 <= c < SERVER ==>                                          // S4
        (s.th[c].BlockedSend? || s.th[c].BlockedCall? <==> s.ep.SendQ? && c in s.ep.q))
  && (forall k :: 0 <= k < 3 && s.caps[k].ReplyCap? ==>                        // S5
        0 <= s.caps[k].tcb < SERVER && s.th[s.caps[k].tcb].BlockedReply?)
  && (forall t :: 0 <= t < 3 && s.th[t].BlockedReply? ==> ReplyCap(t) in s.caps)  // S6
}

// A run from boot: Init first, then one Next step between neighbours.
ghost predicate IsTrace(tr: seq<St>)
{
  |tr| > 0 && Init(tr[0]) && forall i :: 0 <= i < |tr| - 1 ==> Next(tr[i], tr[i + 1])
}
// END SPEC

/* SKELETON · Inv
  Inv is yours: a predicate on one state that holds at Init, is kept by every Next step, and
  gives Safety. Put one conjunct per line, so that an error's related location names the one
  that failed. Find them by counterexamples to induction (R1): start from Safety alone, run
  the milestones, and read which line of Safety (S1-S6, marked at the line ends) each failing
  step lemma (ClientInv, ReplyHalf, RecvHalf, NextInv) names. For S1-S5, ask which state your
  Inv still allows, though no run reaches it, from which that step breaks the line. Add the
  fact about the OLD state that rules it out, and repeat. S6 is different: every step lemma
  with an empty body reports it, even with the finished Inv. That error is a missing witness,
  which the lemma's body supplies (R2, R3), not a missing conjunct.
  Checkpoint, with every other body still empty. Inv := Safety(s): 17 errors. Eleven are in
  the step lemmas: S6 once in each of the four (witnesses), and S2 and S5 in ClientInv, S5 in
  ReplyHalf, S4 in RecvHalf, S2, S4 and S5 in NextInv (conjuncts). The other six are the
  empty bodies of TraceInv (five) and Safe (one).
  STOP HERE to design Inv yourself: try it with this loop, and read on when you are stuck or
  want to compare. The rest of this SKELETON, the SKELETON of ReplyHalf and RecvHalf, and the
  parts of the cheatsheet that its own "Stop here" line lists name the solution's roles. The
  SKELETON of ClientInv does not: use it to write that proof.
  The solution's roles (the formulas are yours; H3 has them):
    1. Safety itself;
    2. the send queue: no thread waits in it twice;
    3. the receive queue: when there is one, it holds the server and nobody else;
    4. the caller slot: empty while the server waits to receive (say "waits" by the server's
       thread state or by the endpoint's kind: both verify);
    5. the reply caps: no two slots hold a reply cap for the same thread (one-shot).   R1
  A role about q names it only under its queue kind (s.ep.SendQ? ==> …): q exists only in
  SendQ and RecvQ. Every role holds at Init, so no Init lemma is needed. Role 4 shows up only
  once ClientInv's forall statement is written, as KeepIn's precondition cs[k] != x.
  Checkpoints, with every other body from the solution. Inv := Safety alone: seven errors,
  "a postcondition could not be proved on this return path" twice in ClientInv (related
  locations S2 and S5) with "a precondition for this call could not be proved" at its KeepIn
  call, once in ReplyHalf (S5), once in RecvHalf (S4), and twice in NextInv at its last `if`
  (the Send case, which falls through; S2 and S5). Without role 2: one error, in RecvHalf,
  related location S4: the dequeued caller is BlockedReply yet still queued. Without role
  3: six errors, the four in ClientInv (S2, S5, role 4 and KeepIn's precondition) and the
  two of the Send case in NextInv (five, without KeepIn's, if role 4 names the endpoint's
  kind). Without role 4: one error, KeepIn's precondition in ClientInv (cs[k] != x): the Call
  would overwrite a full caller slot. Without role 5: one error, in ReplyHalf, related
  location S5: the answer leaves a second cap naming a thread that now runs.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

ghost predicate Inv(s: St)
{
  && Safety(s)
  && (s.ep.SendQ? ==> forall i, j :: 0 <= i < j < |s.ep.q| ==> s.ep.q[i] != s.ep.q[j])
  && (s.ep.RecvQ? ==> s.ep.q == [SERVER])
  && (s.th[SERVER].BlockedRecv? ==> s.caps[CALLER] == NullCap)
  // WHY: the lesson. Answering through one cap must not leave another naming the same thread.
  && (forall i, j :: 0 <= i < j < 3 && s.caps[i].ReplyCap? ==> s.caps[i] != s.caps[j])
}

/* SKELETON · ClientInv
  1. A helper lemma of your own, KeepIn(cs, k, v, x): from x in cs and cs[k] != x, conclude
     x in cs[k := v]. Dafny knows the other direction by itself (a member of cs[k := v] is v
     or was in cs), but not this one: name an index j of x in cs with `:|`, then assert
     cs[k := v][j] == x.                                                                  R2
  2. Send keeps every line by itself, and so does a Call that queues: no step. Only a Call
     into a waiting server writes a slot. For that case, prove S6 of s' in a forall
     statement with `ensures ReplyCap(t) in s'.caps`, over the BlockedReply threads t of s':
     for t == c, assert that the caller slot of s' holds ReplyCap(t) (the new cap is the
     witness); for any other t, call KeepIn at the caller slot.                       R2, R3
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", related locations ensures Inv(s'), Inv's Safety line and S6. The forall statement
  without the assert for t == c, or without the KeepIn call: "possible violation of
  postcondition of forall statement" at its ensures. The forall statement without its
  ensures line: "Warning: the conclusion of the body of this forall statement will not be
  known outside the forall statement" (warnings fail the checker) and the postcondition
  error. KeepIn without its assert: the postcondition of KeepIn.
*/

// MILESTONE (optional: change or delete)
lemma ClientInv(s: St, s': St, c: int, m: int)
  requires Inv(s) && (Send(s, s', c, m) || Call(s, s', c, m))
  ensures Inv(s')
{
  if Call(s, s', c, m) && s.ep.RecvQ? {
    forall t | 0 <= t < 3 && s'.th[t].BlockedReply?
      ensures ReplyCap(t) in s'.caps
    {
      // WHY: the caller slot was empty (role 4), so every old cap is still there.
      if t != c { KeepIn(s.caps, CALLER, ReplyCap(c), ReplyCap(t)); }
      else { assert s'.caps[CALLER] == ReplyCap(t); }
    }
  }
}

lemma KeepIn(cs: seq<Cap>, k: int, v: Cap, x: Cap)
  requires 0 <= k < |cs| && x in cs && cs[k] != x
  ensures x in cs[k := v]
{
  var j :| 0 <= j < |cs| && cs[j] == x;
  // WHY: Dafny proves `in` only from an index that holds the value; j is that index.
  assert cs[k := v][j] == x;
}

/* SKELETON · ReplyHalf and RecvHalf
  ReplyRecv is one step in two halves, so its proof is two lemmas that meet at the state in
  between, AfterReply(s, CALLER, r) (R4). Reply(k, r) is the first half alone.
  1. ReplyHalf: the answer empties slot k, so each OTHER BlockedReply thread needs its cap
     elsewhere: the forall statement of ClientInv, with KeepIn at slot k for every t (t still
     waits, so slot k did not name it).                                                R2, R3
  2. RecvHalf: only a Receive from a BlockedCall head writes a slot, the caller slot. Under
     `if s.ep.SendQ? && s.th[s.ep.q[0]].BlockedCall?`, the forall statement of ClientInv with
     the head q[0] in place of c.                                                        R2, R3
  RecvHalf requires two facts of the state in between: the server runs, and the caller slot
  is empty. ReplyHalf needs no ensures for them: at the call in NextInv, Dafny unfolds
  AfterReply, and Inv(s) says the caller slot names a client, not the server (no step).
  Checkpoints. ReplyHalf with an empty body: one error, the postcondition, related locations
  ensures Inv(AfterReply(s, k, r)), Inv's Safety line and S6. RecvHalf with an empty body:
  the same, in RecvHalf. RecvHalf without the assert for the head: "possible violation of
  postcondition of forall statement". Delete s.caps[CALLER] == NullCap from RecvHalf's
  requires: two errors, the postcondition (related location role 4) and KeepIn's
  precondition. Delete s.th[SERVER].Running?: two postcondition errors (role 3 and S5): a
  server already in the receive queue would join it twice.
*/

// MILESTONE (optional: change or delete)
lemma ReplyHalf(s: St, k: int, r: int)
  requires Inv(s) && SERVER < |s.th| && s.th[SERVER].Running? && 0 <= k < |s.caps|
  ensures Inv(AfterReply(s, k, r))
{
  var s' := AfterReply(s, k, r);
  forall t | 0 <= t < 3 && s'.th[t].BlockedReply?
    ensures ReplyCap(t) in s'.caps
  {
    // WHY: t still waits, so slot k did not name it; its cap is in another slot.
    KeepIn(s.caps, k, NullCap, ReplyCap(t));
  }
}

// MILESTONE (optional: change or delete)
lemma RecvHalf(s: St, s': St)
  requires Inv(s) && Receive(s, s') && s.th[SERVER].Running? && s.caps[CALLER] == NullCap
  ensures Inv(s')
{
  if s.ep.SendQ? && s.th[s.ep.q[0]].BlockedCall? {
    forall t | 0 <= t < 3 && s'.th[t].BlockedReply?
      ensures ReplyCap(t) in s'.caps
    {
      if t != s.ep.q[0] { KeepIn(s.caps, CALLER, ReplyCap(s.ep.q[0]), ReplyCap(t)); }
      else { assert s'.caps[CALLER] == ReplyCap(t); }
    }
  }
}

/* SKELETON · NextInv
  1. Next is five `exists`. Name a step's parameters with `if c, m :| Call(s, s', c, m)
     { … }` and call that step's lemma at them. Chain the cases:
     `… else if r :| ReplyRecv(s, s', r) { … }`, and so on. Send needs no case: Dafny keeps
     Inv across it by itself (no step), so end the chain without an `else` and let Send fall
     through.                                                                              R4
  2. ReplyRecv: ReplyHalf(s, CALLER, r), then RecvHalf(AfterReply(s, CALLER, r), s'). Reply:
     ReplyHalf(s, k, r) alone.                                                              R4
  3. SaveCaller moves the caller slot's cap to slot k: the forall statement once more, with
     the witness index moved. Name an index j of t's old cap with `:|`, and assert that
     s'.caps holds it at (if j == CALLER then k else j).                                 R2, W1
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", related location S6. Without one of the lemma calls (the Call case, RecvHalf, or
  the Reply case): the same error at that case's `if`. Without ReplyHalf in the ReplyRecv
  case: "a precondition for this call could not be proved" at the RecvHalf call. The
  SaveCaller assert at j instead of the moved index: "assertion might not hold" (the cap
  that moved); without the assert: "possible violation of postcondition of forall
  statement".
*/

// MILESTONE (optional: change or delete)
lemma NextInv(s: St, s': St)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
  if c, m :| Call(s, s', c, m) {
    ClientInv(s, s', c, m);
  } else if r :| ReplyRecv(s, s', r) {
    // WHY: the two halves meet at the state in between; Dafny unfolds AfterReply there.
    ReplyHalf(s, CALLER, r);
    RecvHalf(AfterReply(s, CALLER, r), s');
  } else if k :| SaveCaller(s, s', k) {
    forall t | 0 <= t < 3 && s'.th[t].BlockedReply?
      ensures ReplyCap(t) in s'.caps
    {
      var j :| 0 <= j < 3 && s.caps[j] == ReplyCap(t);
      // WHY: the cap moved from the caller slot to slot k; any other slot kept its cap.
      assert s'.caps[if j == CALLER then k else j] == ReplyCap(t);
    }
  } else if k, r :| Reply(s, s', k, r) {
    ReplyHalf(s, k, r);
  }
  // WHY: the remaining case is Send, which keeps Inv with no step.
}

/* SKELETON · Safe
  1. A milestone TraceInv(tr, k): induction on k. For k > 0, TraceInv(tr, k - 1) is the
     induction hypothesis, and NextInv at the pair tr[k - 1], tr[k] (which IsTrace links by
     Next) moves it one step. For k == 0, Init gives Inv: no step.                          R5
  2. Safe's body: one forall statement over the indices of tr, calling TraceInv at each. Its
     body is one lemma call, so it needs no `ensures`; Inv(tr[i]) gives Safety(tr[i]) with no
     step.                                                                                  R5
  Checkpoints, with the solution's Inv and milestones. The empty Safe body (the stub): one
  error, "a postcondition could not be proved on this return path", related location Safe's
  ensures. The forall statement with an empty body: "Warning: Could not find a trigger for
  this quantifier" (warnings fail the checker) and the same error. TraceInv without the
  recursive call: five errors (Dafny lists at most five per lemma), "a precondition for this
  call could not be proved" at the NextInv call. TraceInv without the NextInv call: one
  error, the postcondition of TraceInv, related locations its ensures, Inv's Safety line
  and S6.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// MILESTONE (optional: change or delete)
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
H1. The work is Inv (R1). S5 and S6 say an answer only wakes a waiting caller and every
    waiting caller has a cap. ReplyRecv answers through one slot and empties it: ask what
    must hold of the OTHER slots so that the answered thread is not named again. Then ask
    which Call or Receive could overwrite a full caller slot, and which queue contents let a
    dequeued thread still be queued. The proofs are forall statements whose body names the
    slot that holds each waiting thread's cap (R2, R3), glued by `:|` (R4) and a trace
    induction (R5).
H2. Inv: Safety, plus "no thread twice in the send queue", "the receive queue is exactly
    [SERVER]", "the server is BlockedRecv ==> the caller slot is NullCap", and "no two
    slots hold the same reply cap". KeepIn: `var j :| …; assert cs[k := v][j] == x;`. Each
    step lemma that writes a slot: a forall statement over t with s'.th[t].BlockedReply?,
    ensures ReplyCap(t) in s'.caps, calling KeepIn or asserting the new cap's slot.
H3. && (s.ep.SendQ? ==> forall i, j :: 0 <= i < j < |s.ep.q| ==> s.ep.q[i] != s.ep.q[j])
    && (s.ep.RecvQ? ==> s.ep.q == [SERVER])
    && (s.th[SERVER].BlockedRecv? ==> s.caps[CALLER] == NullCap)
    && (forall i, j :: 0 <= i < j < 3 && s.caps[i].ReplyCap? ==> s.caps[i] != s.caps[j])
    In ClientInv's forall statement (a Call into a waiting server):
      if t != c { KeepIn(s.caps, CALLER, ReplyCap(c), ReplyCap(t)); }
      else { assert s'.caps[CALLER] == ReplyCap(t); }
    SaveCaller: var j :| 0 <= j < 3 && s.caps[j] == ReplyCap(t);
                assert s'.caps[if j == CALLER then k else j] == ReplyCap(t);
*/
