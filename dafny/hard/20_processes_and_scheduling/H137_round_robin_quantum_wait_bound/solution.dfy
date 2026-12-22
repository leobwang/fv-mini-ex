// H137 | Round-robin with time quanta: wait bound in ticks | 60-90 min | state machine, learner-written inductive invariant, position-weighted invariant, sequence rotation, pigeonhole on a small domain, map comprehension, binding guard, trace induction, forall statement, milestones, processes, scheduling, Linux SCHED_RR
// GOAL
//   One CPU runs NT = 3 tasks, named 0, 1 and 2, round-robin with a time quantum of Q = 3 ticks,
//   as Linux's SCHED_RR does (task_tick_rt: every timer tick takes one tick from the running
//   task's time slice; at 0 the slice is refilled and the task goes to the tail of the run queue
//   if another task is ready). A state St has: ready, the run queue (head first); cur, the
//   running task, or IDLE = -1 when the CPU is idle; left, the ticks still left in cur's
//   quantum; blocked, the set of sleeping tasks; and the ghost map waited, where waited[t] counts
//   the ticks t has spent in ready since it was last enqueued (like schedstats' run_delay, but
//   reset at every enqueue; only the proof uses it). Steps, each one atomic step under the
//   run-queue lock (nothing else runs meanwhile): Tick (cur runs one tick: left goes down by 1
//   and every ready task's waited goes up by 1); Expire (left is 0: if ready is non-empty, cur
//   goes to the tail with waited 0 and the head runs with a fresh quantum; otherwise cur keeps
//   the CPU with a fresh quantum); Block (cur goes to sleep at any point of its quantum: the head
//   runs with a fresh quantum, or the CPU goes idle with left 0); Wake(t) (a blocked task t
//   wakes: it runs at once with a fresh quantum if the CPU is idle, otherwise it joins the tail
//   with waited 0). Init: task 0 runs with a full quantum, ready == [1, 2], nothing is blocked,
//   and every waited is 0. Next(s, s'): some step leads from s to s'. IsTrace(tr): tr[0]
//   satisfies Init and every two neighbours are one Next step apart. Safety(s), bounded waiting
//   in ticks: every ready task has waited at most (NT - 1) * Q = 6 ticks (the bound is tight).
//   Prove Safe: every state of every trace satisfies Safety. Safety is not inductive, so you
//   design the inductive invariant Inv (its body is the hole). The milestones are Room (a
//   duplicate-free queue of task names that leaves out one task has at most NT - 1 entries),
//   InvStep (a Next step keeps Inv) and InvAt (Inv holds at every index of a trace). Not
//   modelled: priorities and preemption by a higher one, sched_yield, several CPUs, and Linux's
//   keeping the rest of a blocked task's slice (here every dispatch starts a fresh quantum).
//   Safety only: that every task eventually runs is a Lean problem.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// the quantum in ticks, the number of tasks (named 0 .. NT - 1), and cur's value on an idle CPU
const Q: nat := 3
const NT: int := 3
const IDLE: int := -1

// ready: the run queue, head first; cur: the running task or IDLE; left: ticks left in cur's
// quantum; blocked: sleeping tasks; waited[t]: ticks t has spent in ready since its last enqueue
datatype St = St(ready: seq<int>, cur: int, left: nat, blocked: set<int>, ghost waited: map<int, nat>)

// task 0 runs with a full quantum, tasks 1 and 2 are ready, nobody has waited
ghost predicate Init(s: St)
{
  s == St([1, 2], 0, Q, {}, map[0 := 0, 1 := 0, 2 := 0])
}

// one timer tick: cur uses one tick of its quantum, every ready task waits one more tick
ghost predicate Tick(s: St, s': St)
{
  && s.cur != IDLE && s.left > 0
  && s' == s.(left := s.left - 1,
              waited := map t | t in s.waited :: if t in s.ready then s.waited[t] + 1 else s.waited[t])
}

// the quantum is used up: cur goes to the tail and the head runs, or cur runs on alone
ghost predicate Expire(s: St, s': St)
{
  && s.cur != IDLE && s.left == 0
  && s' == if |s.ready| > 0
           then s.(ready := s.ready[1..] + [s.cur], cur := s.ready[0], left := Q,
                   waited := s.waited[s.cur := 0])
           else s.(left := Q)
}

// cur goes to sleep: the head runs, or the CPU goes idle
ghost predicate Block(s: St, s': St)
{
  && s.cur != IDLE
  && s' == if |s.ready| > 0
           then s.(ready := s.ready[1..], cur := s.ready[0], left := Q, blocked := s.blocked + {s.cur})
           else s.(cur := IDLE, left := 0, blocked := s.blocked + {s.cur})
}

// the sleeping task t wakes: it runs if the CPU is idle, otherwise it joins the tail
ghost predicate Wake(s: St, s': St, t: int)
{
  && t in s.blocked
  && s' == if s.cur == IDLE
           then s.(cur := t, left := Q, blocked := s.blocked - {t})
           else s.(ready := s.ready + [t], blocked := s.blocked - {t}, waited := s.waited[t := 0])
}

// some step leads from s to s'
ghost predicate Next(s: St, s': St)
{
  Tick(s, s') || Expire(s, s') || Block(s, s') || exists t :: Wake(s, s', t)
}

// bounded waiting in ticks
ghost predicate Safety(s: St)
{
  forall t :: t in s.ready ==> t in s.waited && s.waited[t] <= (NT - 1) * Q
}

// a run: it starts at Init and every two neighbours are one step apart
ghost predicate IsTrace(tr: seq<St>)
{
  |tr| > 0 && Init(tr[0]) && forall i :: 0 <= i < |tr| - 1 ==> Next(tr[i], tr[i + 1])
}
// END SPEC

/* SKELETON · Inv
  Inv is yours: a predicate on one state that holds at Init, is kept by every Next step (InvStep)
  and gives Safety. Safety alone is not kept: a task that just joined the tail has waited 0, yet
  everyone ahead of it still runs before it does, and nothing in Safety says how long that takes.
  Write one conjunct per line, so that an error's related location points at the one that
  fails. The solution's roles (the formulas are yours; H3 gives the last one):              R5
    1. names: the keys of waited are exactly the task names 0 .. NT - 1, and ready, cur (when
       not IDLE) and blocked hold only task names;
    2. a partition: no task twice in ready, cur neither in ready nor blocked, no ready task
       blocked;
    3. the CPU is idle only when ready is empty;
    4. left never exceeds Q;
    5. the wait bound made inductive: for the task at position i of ready, its waited plus every
       tick that must still pass before it runs fits in (NT - 1) * Q. Count the ticks cur may
       still use and a full quantum for each task ahead of it (R2).                         R2
  With roles 1-4 and 5, Init gives Inv with no step, and Inv gives Safety with no step.
  Checkpoints, with every other body from the solution (Inv's conjuncts one per line, as in the
  solution). Inv left `true` (the stub's): 6 errors. Five are "a precondition for this call
  could not be proved" at the Room call of the Wake case: one for each of Room's first two
  requires clauses and one for each of the three conjuncts of its third (Dafny reports at most
  5 errors per lemma); the sixth is "a postcondition could not be proved on this return
  path" in Safe. Without role 5: 1 error, that postcondition in Safe. Without role 4, or without
  role 3: 1 error, "a postcondition could not be proved on this return path" in InvStep at the
  Wake case's `if s.cur != IDLE {` line, related locations ensures Inv(s') and role 5. Without
  "no task twice in ready": 3 errors, a Room precondition at each call (related location Room's
  duplicate-free requires) and the postcondition at `} else if t :| Wake(s, s', t) {` (related
  location "cur not in ready").
  Try a checkpoint on a copy: tools/check-file <copy>
*/
ghost predicate Inv(s: St)
{
  // 1. names
  && (forall t :: t in s.waited <==> 0 <= t < NT)
  && (forall i :: 0 <= i < |s.ready| ==> 0 <= s.ready[i] < NT)
  && (s.cur == IDLE || 0 <= s.cur < NT)
  && (forall t :: t in s.blocked ==> 0 <= t < NT)
  // 2. partition
  && (forall i, j :: 0 <= i < j < |s.ready| ==> s.ready[i] != s.ready[j])
  && s.cur !in s.ready
  && s.cur !in s.blocked
  && (forall i :: 0 <= i < |s.ready| ==> s.ready[i] !in s.blocked)
  // 3. idle only with an empty queue (else Wake on an idle CPU would strand the queue)
  && (s.cur == IDLE ==> s.ready == [])
  // 4. WHY: a task joining the tail behind cur must wait for all of cur's left
  && s.left <= Q
  // 5. WHY: the lesson. Position i is charged cur's left plus a full quantum per task ahead.
  && (forall i :: 0 <= i < |s.ready| ==> s.waited[s.ready[i]] + s.left + i * Q <= (NT - 1) * Q)
}

/* SKELETON · Room
  1. If |q| >= NT, then q[0], q[1] and q[2] are task names, pairwise different and different
     from c: four different values in 0 .. 2. The requires are foralls, and Dafny uses them
     only at terms it already has. Assert something that names q[0], q[1] and q[2] (the three
     differences read best); the requires then fire at those terms and Dafny finds the
     contradiction by itself. Otherwise |q| < NT: no step.                                  R1
  Checkpoints. Empty body: 1 error, "a postcondition could not be proved on this return path"
  at the lemma's `{`, related location the ensures. An assert that names only two of the
  entries, such as `assert q[0] != q[1];`: the same error at the `if |q| >= NT {` line.
*/

// MILESTONE (optional: change or delete)
lemma Room(q: seq<int>, c: int)
  requires forall i :: 0 <= i < |q| ==> 0 <= q[i] < NT
  requires forall i, j :: 0 <= i < j < |q| ==> q[i] != q[j]
  requires 0 <= c < NT && c !in q
  ensures |q| <= NT - 1
{
  if |q| >= NT {
    // WHY: names q[0], q[1], q[2], so the requires' foralls fire there; four distinct values
    // in 0 .. 2 is then a contradiction.
    assert q[0] != q[1] && q[0] != q[2] && q[1] != q[2];
  }
}

/* SKELETON · InvStep
  1. Tick and Block: no step. With a good Inv Dafny checks them by itself: Tick adds 1 to
     waited and takes 1 from left (R3 for the map), Block moves everyone up one place (the
     head-dropping half of R2: entry i of s.ready[1..] is s.ready[i + 1]) and replaces the old
     left (at most Q) by a fresh Q.
  2. Expire with a non-empty queue: everyone moves up one place, and the old cur joins the tail
     at position |s.ready| - 1 with waited 0 and a fresh Q ahead of it. Role 5 there needs
     |s.ready| <= NT - 1: call Room at s.ready and s.cur.                                 R1, R2
  3. Wake: the woken task has no name in Next (it is an exists). Name it with a binding guard,
     `else if t :| Wake(s, s', t) { … }`. When the CPU is busy, t joins the tail at position
     |s.ready| behind cur's left, so role 5 needs |s.ready| <= NT - 2: call Room at
     s.ready + [t] and s.cur.                                                             R1, R4
  Checkpoints, with the solution's Inv. Empty body: 1 error, "a postcondition could not be
  proved on this return path" at InvStep's `{`, related locations ensures Inv(s') and role 5.
  Without the Expire call: the same error at the `if Expire(s, s') && |s.ready| > 0 {` line.
  Without the Wake call: the same error at `if s.cur != IDLE {`.
*/

// MILESTONE (optional: change or delete)
lemma InvStep(s: St, s': St)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
  if Expire(s, s') && |s.ready| > 0 {
    // WHY: the old cur lands at position |s.ready| - 1, which must be at most NT - 2.
    Room(s.ready, s.cur);
  } else if t :| Wake(s, s', t) {
    if s.cur != IDLE {
      // WHY: t lands at position |s.ready| behind cur's left; Room on the longer queue gives
      // |s.ready| <= NT - 2.
      Room(s.ready + [t], s.cur);
    }
  }
}

/* SKELETON · InvAt
  1. Induction on k. k == 0: Init gives Inv by itself (no step). k > 0: the recursive call at
     k - 1 (the induction hypothesis), then InvStep on the pair (tr[k - 1], tr[k]), which
     IsTrace links by Next.                                                                 R6
  Checkpoints, with the solution's Inv. Without the InvStep call: 1 error, "a postcondition
  could not be proved on this return path" at `if k > 0 {`, related locations ensures
  Inv(tr[k]) and role 5. Without the recursive call: "a precondition for this call could not
  be proved" at the InvStep call, one per Inv conjunct it cannot show, related location that
  conjunct (5 errors: Dafny stops at 5 per lemma).
*/

// MILESTONE (optional: change or delete)
lemma InvAt(tr: seq<St>, k: nat)
  requires IsTrace(tr) && k < |tr|
  ensures Inv(tr[k])
{
  if k > 0 {
    InvAt(tr, k - 1);
    InvStep(tr[k - 1], tr[k]);
  }
}

/* SKELETON · Safe
  1. One forall statement over the indices of tr; its body is one call, InvAt at i, so it needs
     no `ensures`. Inv(tr[i]) then gives Safety(tr[i]) with no step: the task t at position i
     has waited[t] <= (NT - 1) * Q - left - i * Q.                                          W2
  Checkpoints. Empty body: 1 error, "a postcondition could not be proved on this return path",
  related location the ensures. The forall statement with an empty body: "Warning: Could not
  find a trigger for this quantifier" on the forall line (warnings fail the checker) and the
  same postcondition error.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
lemma Safe(tr: seq<St>)
  requires IsTrace(tr)
  ensures forall i :: 0 <= i < |tr| ==> Safety(tr[i])
// END SPEC
{
  forall i | 0 <= i < |tr| {
    InvAt(tr, i);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The work is Inv (R5). Safety forgets the ticks still to come: charge every ready task for
    them in advance, so that its waited plus what is still ahead of it is bounded. Then Room is
    R1, InvStep needs Room only where a task joins the tail behind cur (Expire, Wake: R2, R4),
    InvAt is R6 and Safe is W2.
H2. Inv: waited's keys are exactly 0 .. NT - 1; ready, cur (unless IDLE) and blocked hold names
    in 0 .. NT - 1; ready has no duplicates, cur is in neither ready nor blocked, no ready task
    is blocked; cur == IDLE ==> ready == []; left <= Q; and the wait bound at every position i:
    waited, plus cur's left, plus i full quanta. Room: assert q[0] != q[1] && q[0] != q[2] &&
    q[1] != q[2]. InvStep: Room(s.ready, s.cur) for Expire; Room(s.ready + [t], s.cur) for a
    Wake on a busy CPU.
H3. && (forall i :: 0 <= i < |s.ready| ==> s.waited[s.ready[i]] + s.left + i * Q <= (NT - 1) * Q)
    InvStep: if Expire(s, s') && |s.ready| > 0 { Room(s.ready, s.cur); }
             else if t :| Wake(s, s', t) { if s.cur != IDLE { Room(s.ready + [t], s.cur); } }
    InvAt:   if k > 0 { InvAt(tr, k - 1); InvStep(tr[k - 1], tr[k]); }
    Safe:    forall i | 0 <= i < |tr| { InvAt(tr, i); }
*/
