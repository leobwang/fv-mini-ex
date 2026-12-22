// M243 | Per-CPU run queues: each task in exactly one queue | 12-18 min | multiset of a sequence, sequence split, binding guard, step lemmas, trace induction, forall statement, state machine, processes, scheduling
// GOAL
//   A scheduler for 3 CPUs keeps one run queue per CPU. A state St(qs, tasks) has qs, a sequence
//   of three queues of task IDs (qs[c] is CPU c's queue, and its head qs[c][0] is the task
//   running on c), and tasks, the set of live tasks. All(qs) is the multiset of every ID in the
//   three queues, and All(qs)[t] is how many times t occurs in them. Safety(s): there are three
//   queues, every task in tasks occurs exactly once in them all together, and no other ID occurs.
//   Init: three empty queues and no tasks. The steps: Spawn(c, t) appends a new task t (not in
//   tasks) to queue c and adds it to tasks; Rotate(c) moves c's head to its tail (the
//   round-robin tick); Exit(c) removes c's head from its queue and from tasks; Steal(th, v)
//   moves the last task of the victim v's queue to the tail of the thief th's queue, where
//   th != v and v's queue holds at least 2 tasks (so v's running task stays). Next(s, s'): one
//   of the steps leads from s to s'. IsTrace(tr): tr[0] satisfies Init, and every two
//   consecutive states of tr are one Next step apart. Prove NextSafe (every step keeps Safety),
//   then Safe (Safety holds at every state of every trace). Linux's per-CPU runqueues reduced
//   to this subset (wake_up_new_task, the tick's round-robin requeue, do_exit's dequeue, and
//   load balancing's detach_task/attach_task): no priorities or vruntime order, no affinity
//   masks, no sleeping tasks. Each step is one atomic step under one big run-queue lock:
//   nothing else runs meanwhile. All, Safety, Init, Next and IsTrace are ghost: code cannot
//   call them.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas below have a SKELETON each: the order in which those entries are used.

// BEGIN SPEC
// A state: the three CPUs' run queues (head = running task) and the set of live tasks.
datatype St = St(qs: seq<seq<int>>, tasks: set<int>)

// Every task ID in the three queues, counted with repetition.
ghost function All(qs: seq<seq<int>>): multiset<int>
  requires |qs| == 3
{
  multiset(qs[0]) + multiset(qs[1]) + multiset(qs[2])
}

// Each live task is in exactly one queue, once; no other ID is queued.
ghost predicate Safety(s: St)
{
  |s.qs| == 3 && forall t :: All(s.qs)[t] == (if t in s.tasks then 1 else 0)
}

// Boot: three empty queues, no tasks.
ghost predicate Init(s: St)
{
  s == St([[], [], []], {})
}

// A new task t joins the tail of CPU c's queue.
ghost predicate Spawn(s: St, s': St, c: int, t: int)
{
  0 <= c < |s.qs| && t !in s.tasks
  && s' == St(s.qs[c := s.qs[c] + [t]], s.tasks + {t})
}

// The tick on CPU c: its running task goes to the tail.
ghost predicate Rotate(s: St, s': St, c: int)
{
  0 <= c < |s.qs| && |s.qs[c]| > 0
  && s' == s.(qs := s.qs[c := s.qs[c][1..] + [s.qs[c][0]]])
}

// The task running on CPU c exits.
ghost predicate Exit(s: St, s': St, c: int)
{
  0 <= c < |s.qs| && |s.qs[c]| > 0
  && s' == St(s.qs[c := s.qs[c][1..]], s.tasks - {s.qs[c][0]})
}

// CPU th pulls the last task of CPU v's queue onto its own tail.
ghost predicate Steal(s: St, s': St, th: int, v: int)
{
  0 <= th < |s.qs| && 0 <= v < |s.qs| && th != v && |s.qs[v]| >= 2
  && s' == s.(qs := s.qs[v := s.qs[v][..|s.qs[v]| - 1]][th := s.qs[th] + [s.qs[v][|s.qs[v]| - 1]]])
}

// One step of some kind, with some parameters.
ghost predicate Next(s: St, s': St)
{
  || (exists c, t :: Spawn(s, s', c, t))
  || (exists c :: Rotate(s, s', c))
  || (exists c :: Exit(s, s', c))
  || (exists th, v :: Steal(s, s', th, v))
}

// A run from boot: Init first, then one Next step between neighbours.
ghost predicate IsTrace(tr: seq<St>)
{
  |tr| > 0 && Init(tr[0]) && forall i :: 0 <= i < |tr| - 1 ==> Next(tr[i], tr[i + 1])
}
// END SPEC

/* SKELETON · NextSafe
  1. Next is a disjunction of four `exists`. Branch on the kind of step and name its
     parameters with a binding guard, one branch per step:
       if c, t :| Spawn(s, s', c, t) { … } else if c :| Rotate(s, s', c) { … }
       else if c :| Exit(s, s', c) { … } else { var th, v :| Steal(s, s', th, v); … }
     In the last branch the other three are ruled out, so Steal's names exist.               R2
  2. Spawn: no step. Its queue grows by a written `+ [t]`, and the verifier does the rest.
  3. Rotate, Exit and Steal each get a helper lemma of their own, written by you outside the
     spec, e.g. RotateSafe(s, s', c) with requires Safety(s) && Rotate(s, s', c) and ensures
     Safety(s'). The branch calls it. Inlining all three proofs in NextSafe runs out of
     resource.                                                                               W1
  4. Each helper's body is one assert: it writes the queue that the step cuts as a `+` of the
     two parts the step separates. Rotate and Exit cut a queue after its head; Steal cuts the
     victim's queue before its last task. No All equation and no case split on which CPU:
     after the split the multiset and count arithmetic is automatic.                         R1
  Checkpoints, each on a copy of the solution. Without the split in RotateSafe (or ExitSafe,
  or StealSafe): one error, "a postcondition could not be proved on this return path" at that
  lemma's `{`, related locations its ensures Safety(s') and the `forall t` part of Safety.
  Without the Spawn branch (the chain starting at Rotate): one error, "cannot establish the
  existence of LHS values that satisfy the such-that predicate" at var th, v :| … . Without
  one helper call in its branch: one error, the postcondition of NextSafe, reported at that
  branch's `{`. The empty body (the stub): the same postcondition error at NextSafe's `{`.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma NextSafe(s: St, s': St)
  requires Safety(s) && Next(s, s')
  ensures Safety(s')
// END SPEC
{
  // WHY: Next only says some parameters exist; each guard names them for the lemma call.
  if c, t :| Spawn(s, s', c, t) {
  } else if c :| Rotate(s, s', c) {
    RotateSafe(s, s', c);
  } else if c :| Exit(s, s', c) {
    ExitSafe(s, s', c);
  } else {
    var th, v :| Steal(s, s', th, v);
    StealSafe(s, s', th, v);
  }
}

// WHY: one lemma per step keeps each split's multiset facts local; all inline runs out of resource.
lemma RotateSafe(s: St, s': St, c: int)
  requires Safety(s) && Rotate(s, s', c)
  ensures Safety(s')
{
  var q := s.qs[c];
  assert q == [q[0]] + q[1..];  // WHY: multiset(q) splits only over a written `+`
}

lemma ExitSafe(s: St, s': St, c: int)
  requires Safety(s) && Exit(s, s', c)
  ensures Safety(s')
{
  var q := s.qs[c];
  assert q == [q[0]] + q[1..];
}

lemma StealSafe(s: St, s': St, th: int, v: int)
  requires Safety(s) && Steal(s, s', th, v)
  ensures Safety(s')
{
  var q := s.qs[v];
  assert q == q[..|q| - 1] + [q[|q| - 1]];  // WHY: Steal cuts the victim before its last task
}

/* SKELETON · Safe
  1. Safety is itself inductive (that is NextSafe), so no stronger invariant is needed. Init
     gives Safety with no step.
  2. A helper lemma SafeAt(tr, i) with {:induction false}, requires IsTrace(tr) and
     0 <= i < |tr|, ensures Safety(tr[i]). Induction on i: when i > 0, SafeAt at i - 1 (the
     induction hypothesis), then NextSafe at the pair tr[i - 1], tr[i], which IsTrace links by
     Next. When i == 0: no step.                                                             R3
  3. Safe's body: one forall statement over 0 <= i < |tr| that calls SafeAt.                 R4
  Checkpoints, each on a copy of the solution. Without the recursive call: two errors, both "a
  precondition for this call could not be proved" at the NextSafe call, related locations
  Safety(s) in NextSafe's requires and then one conjunct of Safety each (|s.qs| == 3, and the
  `forall t` part). Without the NextSafe call: one error, "a postcondition could not be proved
  on this return path" at the `{` of `if i > 0`, related location SafeAt's ensures. The empty
  Safe body (the stub): one error, the same postcondition message at Safe's `{`, related
  location its ensures. Without {:induction false}: still verifies; the recursive call is
  what supplies the hypothesis either way.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma Safe(tr: seq<St>)
  requires IsTrace(tr)
  ensures forall i :: 0 <= i < |tr| ==> Safety(tr[i])
// END SPEC
{
  forall i | 0 <= i < |tr| {
    SafeAt(tr, i);
  }
}

lemma {:induction false} SafeAt(tr: seq<St>, i: int)
  requires IsTrace(tr) && 0 <= i < |tr|
  ensures Safety(tr[i])
{
  if i > 0 {
    SafeAt(tr, i - 1);  // WHY: the induction hypothesis, Safety(tr[i - 1])
    NextSafe(tr[i - 1], tr[i]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Safety is inductive, so the work is one step (NextSafe) plus the trace induction (Safe).
    In NextSafe, name each step's parameters with a binding guard (R2) and give each step
    that cuts a queue its own lemma, as W1 does for Play. Safe is R3 then R4.
H2. A step lemma needs one split of the queue the step cuts, at the point where it cuts it
    (R1): Rotate and Exit after the head, Steal before the victim's last task. Safe: a
    helper SafeAt(tr, i) by induction on i (R3), then forall i | 0 <= i < |tr| (R4).
H3. RotateSafe and ExitSafe:  var q := s.qs[c];  assert q == [q[0]] + q[1..];
    StealSafe:                var q := s.qs[v];  assert q == q[..|q| - 1] + [q[|q| - 1]];
    SafeAt:  if i > 0 { SafeAt(tr, i - 1); NextSafe(tr[i - 1], tr[i]); }
    Safe:    forall i | 0 <= i < |tr| { SafeAt(tr, i); }
*/
