// H156 | Conservative parallel DES (Chandy-Misra-Bryant) never receives a straggler | 40-75 min | state machine, inductive invariant design, FIFO channels as sequences, facts across sender and receiver, Step datatype for Next, such-that with match, induction along a run, parallel discrete-event simulation, milestones
// GOAL
//   Two logical processes, p = 0 and p = 1 (Pid; Other(p) is the other one), simulate one system
//   together. Each handles its own events in time order at its own pace, with no shared clock.
//   Times are integer ticks. Process p's local virtual time lvt is the time of the last event it
//   processed; pending is the set of times of the events waiting at p (only the times are kept, so
//   events that wait at p for the same time count as one); trace lists the times of the events it
//   has processed, in processing order. The processes send each other messages: a Msg(ts, isReal)
//   has a timestamp ts, and is an event to process at time ts (isReal) or a null message, which
//   only promises that nothing earlier than ts will follow. ch[p] is the channel into p from
//   Other(p), a FIFO queue, head first: it loses, duplicates and reorders nothing.
//   inClock is the timestamp of the last message p received, lastSent of the last one p sent.
//   A straggler is a message whose ts is smaller than the receiver's lvt: an event in the past of
//   a process that has already moved on. The conservative protocol of Chandy, Misra and Bryant
//   never undoes work, so it must never let one happen. Its steps (the datatype Step):
//   Send(p, m): p appends m to ch[Other(p)], with m.ts >= lvt + LOOK (LOOK, the lookahead, is 2
//   ticks) and m.ts >= lastSent. Recv(p): p takes the head of ch[p]; a real event joins pending.
//   Process(p, t): p processes its earliest pending event, but only at a safe time t <= inClock.
//   Schedule(p, t): p adds an event of its own at a time t >= lvt. Next is any one step. Init:
//   lvt, inClock and lastSent are 0, no pending event is earlier than 0, traces and channels are
//   empty. A run (IsRun) is a sequence of states that starts in Init, each following from the one
//   before by Next. Ties are allowed everywhere: a message with ts == lvt is no straggler.
//   Safety(s): both traces are non-decreasing, and no message on its way to p has ts < lvt of p.
//   Prove NoStraggler: Safety holds in every state of every run. Safety is not inductive, so you
//   design the invariant Inv, outside the frozen spec (the stub's `true` is a placeholder).
//   Lookahead and null messages are there for progress (so that no process waits forever), which
//   is not claimed here: Safety holds without them.
//
// GUIDE
//   Entries R1–R7 and W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used. The MILESTONES
//   after it are its helper lemmas.

// BEGIN SPEC
// The two logical processes, and the other one of the two.
type Pid = p: int | 0 <= p < 2

function Other(p: Pid): Pid
{
  1 - p
}

const LOOK: int := 2   // the lookahead, in ticks

// ts: the timestamp, in ticks. isReal: true for an event, false for a null message (a promise).
datatype Msg = Msg(ts: int, isReal: bool)

datatype LP = LP(
  lvt: int,           // local virtual time: the time of the last event processed here
  inClock: int,       // the timestamp of the last message received here
  lastSent: int,      // the timestamp of the last message sent from here
  pending: set<int>,  // the times of the events that wait here
  trace: seq<int>)    // the times of the events processed here, in processing order

datatype St = St(
  lp: seq<LP>,        // lp[p]: the local state of process p
  ch: seq<seq<Msg>>)  // ch[p]: the FIFO channel into p, from Other(p), head first

ghost predicate WF(s: St)
{
  |s.lp| == 2 && |s.ch| == 2
}

ghost predicate Init(s: St)
{
  && WF(s)
  && forall p: Pid ::
       && s.lp[p].lvt == 0 && s.lp[p].inClock == 0 && s.lp[p].lastSent == 0
       && (forall t :: t in s.lp[p].pending ==> t >= 0)
       && s.lp[p].trace == [] && s.ch[p] == []
}

// p sends m to Other(p): not earlier than its own time plus the lookahead, and never with a
// smaller timestamp than the message it sent before.
ghost predicate Send(s: St, s': St, p: Pid, m: Msg)
{
  && WF(s)
  && m.ts >= s.lp[p].lvt + LOOK
  && m.ts >= s.lp[p].lastSent
  && s' == s.(lp := s.lp[p := s.lp[p].(lastSent := m.ts)],
              ch := s.ch[Other(p) := s.ch[Other(p)] + [m]])
}

// p receives the message at the head of its channel. An event joins the pending ones.
ghost predicate Recv(s: St, s': St, p: Pid)
{
  && WF(s)
  && |s.ch[p]| > 0
  && var m := s.ch[p][0];
     var more := if m.isReal then {m.ts} else {};
     s' == s.(lp := s.lp[p := s.lp[p].(inClock := m.ts, pending := s.lp[p].pending + more)],
              ch := s.ch[p := s.ch[p][1..]])
}

// p processes its earliest pending event, at time t, if t is safe: t <= inClock.
ghost predicate Process(s: St, s': St, p: Pid, t: int)
{
  && WF(s)
  && t in s.lp[p].pending
  && (forall u :: u in s.lp[p].pending ==> t <= u)
  && t <= s.lp[p].inClock
  && s' == s.(lp := s.lp[p := s.lp[p].(lvt := t, pending := s.lp[p].pending - {t},
                                       trace := s.lp[p].trace + [t])])
}

// p schedules an event of its own, not in its past.
ghost predicate Schedule(s: St, s': St, p: Pid, t: int)
{
  && WF(s)
  && t >= s.lp[p].lvt
  && s' == s.(lp := s.lp[p := s.lp[p].(pending := s.lp[p].pending + {t})])
}

// Which action a step takes, and with which arguments.
datatype Step =
  | SendStep(p: Pid, m: Msg)
  | RecvStep(p: Pid)
  | ProcessStep(p: Pid, t: int)
  | ScheduleStep(p: Pid, t: int)

ghost predicate NextStep(s: St, s': St, st: Step)
{
  match st
  case SendStep(p, m) => Send(s, s', p, m)
  case RecvStep(p) => Recv(s, s', p)
  case ProcessStep(p, t) => Process(s, s', p, t)
  case ScheduleStep(p, t) => Schedule(s, s', p, t)
}

ghost predicate Next(s: St, s': St)
{
  exists st: Step :: NextStep(s, s', st)
}

ghost predicate IsRun(b: seq<St>)
{
  && |b| >= 1
  && Init(b[0])
  && forall k :: 0 <= k < |b| - 1 ==> Next(b[k], b[k + 1])
}

ghost predicate NonDecreasing(t: seq<int>)
{
  forall i, j :: 0 <= i < j < |t| ==> t[i] <= t[j]
}

ghost predicate Safety(s: St)
{
  && WF(s)
  && forall p: Pid ::
       // each process handles its events in time order
       && NonDecreasing(s.lp[p].trace)
       // no straggler: no message on its way to p is earlier than p's own time
       && forall k :: 0 <= k < |s.ch[p]| ==> s.ch[p][k].ts >= s.lp[p].lvt
}
// END SPEC

/* SKELETON · NoStraggler
  The work is finding Inv, in the first milestone below NoStraggler. Once it is right, InitInv,
  the four action lemmas and InvSafe verify with EMPTY bodies. Steps 1–3 do not depend on what
  Inv says: write them first, and every error left after that is about Inv.
  1. NextInv: name the action with var st: Step :| …, then match st, and call the action's lemma
     in its case.                                                                             R1
  2. InvAt: induction on k. At 0, InitInv; otherwise the call at k - 1, then NextInv at the step
     from b[k - 1] to b[k].                                                               R6, W2
  3. NoStraggler: a forall statement over k. In its body, InvAt at k, then InvSafe.       R7, W2
  4. Inv, found from failing steps. Start with Safety(s) as Inv. An error at an action lemma
     usually means that this action leads from some state your Inv allows to a state it does not
     allow. Ask what is wrong with the state BEFORE the step, and add the fact that rules it
     out. If you find no such state, the verifier may need a fact of Inv in another form: to it,
     a fact about neighbours in a sequence is not the same as one about any two positions.
                                                                                      R3, R4, W1
     Then replace Safety(s) by WF(s) and one line per fact, each with its own forall over p, so
     that the related location of an error names the fact that broke.                         R5
     The solution has WF(s) and seven such lines. Their roles are of three kinds (H2 lists them
     one by one, if the search gets stuck):
       - one process's own data, each part against the others: lvt, inClock, pending, trace;
       - the messages on one channel, against each other;                                     R3
       - a channel against its two ends, inClock at the receiver and lastSent at the sender:
         the messages against each end, and the ends against each other, which must also say
         something when the channel is empty.                                             R4, W1
     A step changes one process, and Recv and Send also one channel; everything else stays the
     same with no step from you.                                                              R2
  Checkpoints. An error at a lemma with an empty body is "a postcondition could not be proved on
  this return path", at its `{`; the related location is the line of Inv or Safety that fails.
  - The stub: four of these errors, one at NoStraggler and three at InvSafe. The other milestones
    pass, because any lemma about `true` does: they are not done until Inv is.
  - Steps 1–3 done and Inv = Safety(s): two errors, at SendInv and ProcessInv.
  - Steps 1–3 done and Inv complete except for one line: one to four errors, all at SendInv,
    RecvInv, ProcessInv or InvSafe. H2 says which, line by line. An error at InitInv or
    ScheduleInv is of another kind: none of the solution's lines causes one there, so suspect a
    line that is too strong.
  - With Inv complete, a missing call. InvAt without the call at k - 1: "a precondition for this
    call could not be proved" at the NextInv call, five times, each with another line of Inv as
    related location (Dafny stops after five errors per lemma). NoStraggler without the InvAt
    call: the same message, five times, at the InvSafe call; two of the five point at WF(s), one
    for each half of it. An empty NoStraggler: one postcondition error. An empty InvAt: five.
  - With Inv complete, NextInv verifies with an empty body too, and InvAt and NoStraggler verify
    without their InitInv, NextInv and InvSafe calls: the verifier reads the definitions and
    redoes those one-step proofs. Keep the calls: they say what each step of the proof is.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma NoStraggler(b: seq<St>)
  requires IsRun(b)
  ensures forall k :: 0 <= k < |b| ==> Safety(b[k])
// END SPEC
{
  forall k | 0 <= k < |b|
    ensures Safety(b[k])
  {
    InvAt(b, k);
    InvSafe(b[k]);
  }
}

// MILESTONE (optional: change or delete; 8 other declarations use Inv)
// The inductive invariant you design (SKELETON step 4), with its first obligation.
ghost predicate Inv(s: St)
{
  && WF(s)
  && (forall p: Pid :: s.lp[p].lvt <= s.lp[p].inClock)
  && (forall p: Pid, t :: t in s.lp[p].pending ==> s.lp[p].lvt <= t)
  && (forall p: Pid :: NonDecreasing(s.lp[p].trace))
  && (forall p: Pid, i :: 0 <= i < |s.lp[p].trace| ==> s.lp[p].trace[i] <= s.lp[p].lvt)
  && (forall p: Pid, i, j :: 0 <= i < j < |s.ch[p]| ==> s.ch[p][i].ts <= s.ch[p][j].ts)
  && (forall p: Pid, i :: 0 <= i < |s.ch[p]| ==>
        s.lp[p].inClock <= s.ch[p][i].ts <= s.lp[Other(p)].lastSent)
  // WHY: not a consequence of the line above, which says nothing when ch[p] is empty.
  && (forall p: Pid :: s.lp[p].inClock <= s.lp[Other(p)].lastSent)
}

lemma InitInv(s: St)
  requires Init(s)
  ensures Inv(s)
{
}

// MILESTONE (optional: change or delete)
// One lemma per action. Their bodies stay empty once Inv is right: a failing one is asking for
// a change to Inv, not for a proof step.
lemma SendInv(s: St, s': St, p: Pid, m: Msg)
  requires Inv(s) && Send(s, s', p, m)
  ensures Inv(s')
{
}

lemma RecvInv(s: St, s': St, p: Pid)
  requires Inv(s) && Recv(s, s', p)
  ensures Inv(s')
{
}

lemma ProcessInv(s: St, s': St, p: Pid, t: int)
  requires Inv(s) && Process(s, s', p, t)
  ensures Inv(s')
{
}

lemma ScheduleInv(s: St, s': St, p: Pid, t: int)
  requires Inv(s) && Schedule(s, s', p, t)
  ensures Inv(s')
{
}

// MILESTONE (optional: change or delete)
// Any step: name it, then one case per action.
lemma NextInv(s: St, s': St)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
  var st: Step :| NextStep(s, s', st);
  match st
  case SendStep(p, m) => SendInv(s, s', p, m);
  case RecvStep(p) => RecvInv(s, s', p);
  case ProcessStep(p, t) => ProcessInv(s, s', p, t);
  case ScheduleStep(p, t) => ScheduleInv(s, s', p, t);
}

// MILESTONE (optional: change or delete)
lemma InvSafe(s: St)
  requires Inv(s)
  ensures Safety(s)
{
}

// MILESTONE (optional: change or delete)
// Inv holds at every index of a run.
lemma InvAt(b: seq<St>, k: nat)
  requires IsRun(b) && k < |b|
  ensures Inv(b[k])
{
  if k == 0 {
    InitInv(b[0]);
  } else {
    InvAt(b, k - 1);
    NextInv(b[k - 1], b[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Why is it safe for p to process an event at t <= inClock? Because every message still on its
    way to p has a timestamp of at least inClock. Safety only compares those messages with lvt.
    State the stronger fact, then see which action breaks it (W1), and look at the state before.
H2. Order the numbers along one channel, from the receiver to the sender: p's lvt, p's inClock,
    the messages on ch[p] from head to tail, Other(p)'s lastSent. They never go down. On p's own
    side: trace entries, then lvt, then pending events. The solution's facts, by role:
      a. p's own time against the promise p has received;
      b. the pending events against p's own time;
      c. the trace: its order, and its entries against p's own time (two lines);
      d. the messages on one channel against each other, for ANY two of them (R3);
      e. each message on ch[p] against both ends: what the receiver has seen (inClock) and what
         the sender has sent (lastSent);
      f. the two ends against each other, with no message in between: what the receiver has seen
         never exceeds what the sender has sent (R4, W1). When ch[p] is empty, e says nothing.
    Which one is missing? With SKELETON steps 1–3 done and Inv complete except for one fact:
      without a: two errors, at RecvInv (related location b) and at InvSafe;
      without b: two errors, both at ProcessInv (related location: each half of c);
      without c's order: one error, at InvSafe; without its other half: one, at ProcessInv;
      without d: one error, at RecvInv (e);
      with d only for neighbours (i and i + 1): the same error. No bad state is behind this one:
        that Inv allows the same states, but the verifier would need an induction to see it;
      without e: four errors, at SendInv (d), RecvInv (a and f) and InvSafe;
      without f: one error, at SendInv (e).
H3. One line each, after WF(s) (R5):
      forall p: Pid :: s.lp[p].lvt <= s.lp[p].inClock
      forall p: Pid, t :: t in s.lp[p].pending ==> s.lp[p].lvt <= t
      forall p: Pid :: NonDecreasing(s.lp[p].trace)
      forall p: Pid, i :: 0 <= i < |s.lp[p].trace| ==> s.lp[p].trace[i] <= s.lp[p].lvt
      forall p: Pid, i, j :: 0 <= i < j < |s.ch[p]| ==> s.ch[p][i].ts <= s.ch[p][j].ts
      forall p: Pid, i :: 0 <= i < |s.ch[p]| ==> (inClock of p) <= s.ch[p][i].ts <= (lastSent
        of Other(p)), and the last fact is the same chain with the message left out.
    NextInv: var st: Step :| NextStep(s, s', st); match st, then case SendStep(p, m) =>
    SendInv(s, s', p, m); and so on (R1).
*/
