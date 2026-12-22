// M241 | Round-robin bounded waiting | 10-15 min | datatype of events, fold over a trace, generalizing a lemma, own helper lemma, automatic induction, well-formed ensures, scheduling
// GOAL
//   A round-robin scheduler keeps its ready tasks in a run queue q: seq<int> of task IDs, and
//   the task at the head, q[0], has the CPU. An event Op is Dispatch (the running task's time
//   slice ends: it moves from the head to the tail), Block (the running task blocks and leaves
//   the queue) or Arrive(t) (task t becomes ready, created or woken, and joins at the tail);
//   Dispatch and Block do nothing on an empty queue. Apply1(q, op) is the queue after one
//   event, Run(q, ops) the queue after the events ops: seq<Op> in order, and HeadSteps(ops) the
//   number of Dispatch and Block events in ops. Run and HeadSteps peel off the LAST event, the
//   way a trace grows. Prove BoundedWait: the task at position i of q holds the CPU after
//   exactly i head steps, however many arrivals come in between. This is bounded waiting as a
//   counting safety property: it bounds the wait in events and never says "eventually". The
//   subset is Linux SCHED_RR at one priority level (requeue at the tail when the slice expires,
//   dequeue on block, enqueue at the tail on wakeup); no priorities, no sched_yield, no slice
//   lengths (the wait in ticks is a hard problem).
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// One scheduler event: the slice ends, the running task blocks, or task t becomes ready.
datatype Op = Dispatch | Block | Arrive(t: int)

// The run queue after one event; q[0] is the running task.
function Apply1(q: seq<int>, op: Op): seq<int>
{
  match op
  case Dispatch => if |q| == 0 then q else q[1..] + [q[0]]
  case Block => if |q| == 0 then q else q[1..]
  case Arrive(t) => q + [t]
}

// The run queue after the events ops, in order: the last event is applied last.
function Run(q: seq<int>, ops: seq<Op>): seq<int>
{
  if |ops| == 0 then q else Apply1(Run(q, ops[..|ops| - 1]), ops[|ops| - 1])
}

// How many events in ops are head steps (Dispatch or Block).
function HeadSteps(ops: seq<Op>): nat
{
  if |ops| == 0 then 0 else HeadSteps(ops[..|ops| - 1]) + (if ops[|ops| - 1].Arrive? then 0 else 1)
}
// END SPEC

/* SKELETON · BoundedWait
  1. BoundedWait cannot be proved by induction as it stands. Run peels off the last event, so
     an induction hypothesis is about Run(q, ops[..|ops| - 1]), and when the last event is a
     head step that shorter run has i - 1 head steps: q[i] is not at the head there but one
     place behind it, and BoundedWait says nothing about that. Calling BoundedWait on it with
     i - 1 is allowed and useless: it is about q[i - 1].                                     R4
  2. So write a lemma of your own, outside the spec regions (after BoundedWait's body, say):
     a general statement that holds after EVERY run with at most i head steps, not only after
     exactly i. It says where q[i] is after such a run (work out how each of the three events
     moves it). Its requires: whatever makes every index in its statement legal.             R1
  3. Its ensures, two clauses in this order: that position is an index of Run(q, ops); then
     the task at that position is q[i]. The first makes the second's index legal.            R2
  4. Its body: no step. Dafny's automatic induction proves it: the lemma's own statement at
     ops[..|ops| - 1] is what each of the three events needs, and Dafny unfolds Run,
     HeadSteps and Apply1 one level by itself. (Marked {:induction false}, it needs that one
     call, under if |ops| > 0.)                                                              R3
  5. BoundedWait's body: one call of your lemma at (q, ops, i). With HeadSteps(ops) == i the
     position is 0: no further step.                                                         R4, W1
  Checkpoints. The empty body (the stub): two errors, "a postcondition could not be proved on
  this return path", related locations |Run(q, ops)| > 0 and Run(q, ops)[0] == q[i]. Calling
  BoundedWait(q, ops[..|ops| - 1], i - 1) under if |ops| > 0 && !ops[|ops| - 1].Arrive?: the
  same two errors. Your lemma without the first ensures of step 3: three errors, "index out of
  range" and "a postcondition could not be proved on this return path" at its other ensures,
  and the postcondition error at BoundedWait's |Run(q, ops)| > 0. Your lemma with the requires
  0 <= i < |q| (no bound on the head steps): two errors, "index out of range" and the
  postcondition error, both at its second ensures. Your lemma marked {:induction false} with an
  empty body: two errors, the postcondition error at each of its ensures.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma BoundedWait(q: seq<int>, ops: seq<Op>, i: int)
  requires 0 <= i < |q|
  requires HeadSteps(ops) == i
  ensures |Run(q, ops)| > 0 && Run(q, ops)[0] == q[i]
// END SPEC
{
  // WHY: BoundedWait alone is not inductive (Run's shorter run has q[i] one place behind the
  // head); Position is the general statement, here at HeadSteps(ops) == i, so position 0.
  Position(q, ops, i);
}

// After at most i head steps, q[i] is i - HeadSteps(ops) places behind the head.
lemma Position(q: seq<int>, ops: seq<Op>, i: int)
  requires HeadSteps(ops) <= i < |q|
  // WHY: this clause first, so the index in the next one is legal.
  ensures i - HeadSteps(ops) < |Run(q, ops)|
  ensures Run(q, ops)[i - HeadSteps(ops)] == q[i]
{
  // WHY: empty: automatic induction uses Position at ops[..|ops| - 1], the shorter run.
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The theorem is about the head only, and the head is the end of a countdown: one head step
    before the end q[i] is at position 1, two before at position 2. Generalize from position 0
    to every position, the way R4 generalizes Fast's accumulator from 0 to any acc (and W1's
    lift goes from "back where it started" to "where it is").
H2. A head step moves q[i] one place toward the head (while head steps remain it is not at
    the head, so Block does not remove it); Arrive does not move it. So after h <= i head
    steps q[i] is at position i - h. State that with a requires bounding h (R1) and two
    ensures (R2); its body is empty (R3); BoundedWait's body calls it (R4).
H3. lemma Position(q: seq<int>, ops: seq<Op>, i: int)
      requires HeadSteps(ops) <= i < |q|
      ensures i - HeadSteps(ops) < |Run(q, ops)|
      ensures Run(q, ops)[i - HeadSteps(ops)] == q[i]
    {
    }
    and BoundedWait's body: Position(q, ops, i);
*/
