// M244 | Wait queue never loses a wakeup | 15-20 min | state machine, inductive invariant stronger than safety, pc-dependent conjuncts, trace induction, forall statement, witness run, processes, wait queue, Linux prepare_to_wait
// GOAL
//   One sleeper task waits, through a wait queue, for a condition cond that one waker task makes
//   true, as in Linux's wait loop (prepare_to_wait, test cond, schedule(), finish_wait) and its
//   waker (cond := true, then wake_up). St is the state: sleeper and waker are the two program
//   counters (pcs: the step each task runs next); cond is the condition; queued says the sleeper
//   is on the wait queue; armed is the sleeper's task state, true for TASK_INTERRUPTIBLE (about
//   to sleep) and false for TASK_RUNNING; asleep says the sleeper is descheduled. Sleeper steps:
//   Prepare (at S0: prepare_to_wait sets queued and armed; go to S1); Test (at S1: go to S3 if
//   cond holds, else to S2); Schedule (at S2: schedule() sets asleep := armed, so it sleeps only
//   if no wake_up has reset armed meanwhile; go to S3); Finish (at S3, once not asleep:
//   finish_wait clears armed and queued; go to SDone). Waker steps: SetCond (at WSet: cond :=
//   true; go to WWake); WakeUp (at WWake: wake_up clears armed and asleep if the sleeper is
//   queued, and leaves them unchanged otherwise; go to WDone). Each step is one atomic
//   transition, and the two tasks' steps interleave in any order; Test is a separate step from
//   Schedule because Linux tests cond outside the wait-queue lock. Init: both tasks at their
//   first pc, all flags false. Next(s, s'): some step leads from s to s'. IsTrace(tr): tr[0]
//   satisfies Init and every two consecutive states of tr are one Next step apart. Safety(s), no
//   lost wakeup: the waker is never done while the sleeper is asleep (nobody is left to wake
//   it). Prove Safe: every state of every trace satisfies Safety. The steps do not keep Safety on
//   its own, so you write Inv, a stronger predicate that they do keep. Then prove BugTrace for
//   the buggy order `if (!cond) { prepare_to_wait; schedule(); finish_wait }`, which tests cond
//   before preparing: TestFirst (at S0: SDone if cond holds, else S1) and PrepareLate (at S1:
//   Prepare's flags, then S2). NextBad and IsTraceBad are Next and IsTrace with those two steps
//   in place of Prepare and Test. Some bad trace ends in a lost wakeup. One sleeper, one waker,
//   one condition; no signals, timeouts, exclusive waiters or spurious wakeups, so after
//   schedule() the sleeper goes to finish_wait without testing cond again.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Inv and the two lemmas below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
// The sleeper's next step, and the waker's.
datatype SPc = S0 | S1 | S2 | S3 | SDone
datatype WPc = WSet | WWake | WDone

// One state of the run: the two pcs and the four shared flags.
datatype St = St(sleeper: SPc, waker: WPc, cond: bool, queued: bool, armed: bool, asleep: bool)

ghost predicate Init(s: St)
{
  s == St(S0, WSet, false, false, false, false)
}

// prepare_to_wait: on the queue, task state TASK_INTERRUPTIBLE.
ghost predicate Prepare(s: St, s': St)
{
  s.sleeper == S0 && s' == s.(sleeper := S1, queued := true, armed := true)
}

// The sleeper tests cond, outside the wait-queue lock: on to finish_wait if it holds, else to
// schedule().
ghost predicate Test(s: St, s': St)
{
  s.sleeper == S1 && s' == s.(sleeper := if s.cond then S3 else S2)
}

// schedule(): deschedules the sleeper only if its task state is still TASK_INTERRUPTIBLE.
ghost predicate Schedule(s: St, s': St)
{
  s.sleeper == S2 && s' == s.(sleeper := S3, asleep := s.armed)
}

// finish_wait, once running again: task state TASK_RUNNING, off the queue.
ghost predicate Finish(s: St, s': St)
{
  s.sleeper == S3 && !s.asleep && s' == s.(sleeper := SDone, queued := false, armed := false)
}

ghost predicate SetCond(s: St, s': St)
{
  s.waker == WSet && s' == s.(waker := WWake, cond := true)
}

// wake_up: a queued sleeper gets task state TASK_RUNNING and is runnable again.
ghost predicate WakeUp(s: St, s': St)
{
  && s.waker == WWake
  && s' == (if s.queued then s.(waker := WDone, armed := false, asleep := false)
            else s.(waker := WDone))
}

ghost predicate Next(s: St, s': St)
{
  || Prepare(s, s') || Test(s, s') || Schedule(s, s') || Finish(s, s')
  || SetCond(s, s') || WakeUp(s, s')
}

// No lost wakeup.
ghost predicate Safety(s: St)
{
  !(s.waker == WDone && s.asleep)
}

ghost predicate IsTrace(tr: seq<St>)
{
  |tr| > 0 && Init(tr[0]) && forall i :: 0 <= i < |tr| - 1 ==> Next(tr[i], tr[i + 1])
}

// The buggy order, first step: test cond before preparing; done if it holds.
ghost predicate TestFirst(s: St, s': St)
{
  s.sleeper == S0 && s' == s.(sleeper := if s.cond then SDone else S1)
}

// The buggy order, second step: prepare_to_wait only after the test.
ghost predicate PrepareLate(s: St, s': St)
{
  s.sleeper == S1 && s' == s.(sleeper := S2, queued := true, armed := true)
}

ghost predicate NextBad(s: St, s': St)
{
  || TestFirst(s, s') || PrepareLate(s, s') || Schedule(s, s') || Finish(s, s')
  || SetCond(s, s') || WakeUp(s, s')
}

ghost predicate IsTraceBad(tr: seq<St>)
{
  |tr| > 0 && Init(tr[0]) && forall i :: 0 <= i < |tr| - 1 ==> NextBad(tr[i], tr[i + 1])
}
// END SPEC

/* SKELETON · Inv
  Yours to write: a predicate on one state that holds at Init, is kept by every Next step, and
  gives Safety. Safety alone is not kept: from a state where the sleeper is asleep but not on
  the queue, WakeUp finishes the waker and leaves the sleeper asleep. No run reaches that state,
  but Safety does not say so, and it is not the only such state. Inv's conjuncts, one line
  each:                                                                                      R1
    1. Safety itself.
    2. The sleeper is asleep only at S3.
    3. Once the waker has left WSet, cond is true.
    4. The sleeper is on the queue at S1, S2 and S3.
    5. One more fact, about armed: which step could still put the sleeper to sleep after the
       waker is done, from which state, and why does no run reach that state? (HINTS H3)
  Dafny checks that every step keeps Inv by itself, inside Safe's helper below. When Inv lacks a
  conjunct, the error's related location is the conjunct a step BROKE, not the one that is
  missing: ask which step breaks it, from which state your Inv still allows.
  Checkpoints (on the solution). Inv left `true` (the stub's): 1 error, "a postcondition could
  not be proved on this return path" in Safe, related location Safe's ensures. Inv := Safety
  alone, or the solution's Inv without conjunct 2 or 5: 1 error, the same message in TraceInv,
  related locations TraceInv's ensures, Inv's Safety line and Safety's body. Without conjunct
  3: 1 error there, related location conjunct 5's `!s.armed` (Test can now reach S2 after the
  waker is done). Without conjunct 4: 2 errors there, one related to Safety as above and one to
  conjunct 5's `!s.armed`. Without conjunct 1: the error in Safe again.
  Try a checkpoint on a copy: tools/check-file <copy>
*/
ghost predicate Inv(s: St)
{
  && Safety(s)
  // WHY: only Schedule sets asleep, and it moves to S3; Finish needs !asleep to leave S3.
  && (s.asleep ==> s.sleeper == S3)
  // WHY: so Test never sends the sleeper to S2 once the waker is done.
  && (s.waker != WSet ==> s.cond)
  // WHY: Prepare queues the sleeper before the test and only Finish dequeues it, so every
  // wake_up after Prepare reaches it.
  && (s.sleeper == S1 || s.sleeper == S2 || s.sleeper == S3 ==> s.queued)
  // WHY: the lesson. A sleeper at S2 tested cond false, before SetCond; the wake_up that came
  // after found it queued and reset armed, so schedule() returns at once. Preparing BEFORE the
  // test is what makes this hold: the test runs outside the lock, yet a wake_up after it can
  // still reach the sleeper and cancel the sleep.
  && (s.sleeper == S2 && s.waker == WDone ==> !s.armed)
}

/* SKELETON · Safe
  1. A helper lemma TraceInv(tr, k), with requires IsTrace(tr) && k < |tr| and ensures
     Inv(tr[k]): induction on k. For k > 0, the recursive call TraceInv(tr, k - 1) is the
     induction hypothesis; IsTrace gives the Next step from tr[k - 1] to tr[k], and Dafny shows
     that the step keeps Inv by itself: no further step. For k == 0, Init gives Inv: no step.
     Dafny does not do this induction by itself here.                                       R2
  2. Safe's body: one forall statement over the indices of tr, calling TraceInv at each. Its
     body is one lemma call, so it needs no `ensures`; Inv(tr[i]) gives Safety(tr[i]) with no
     step.                                                                              R3, W1
  Checkpoints (on the solution). The stub (empty body): 1 error, "a postcondition could not be
  proved on this return path", related location Safe's ensures. TraceInv without the recursive
  call: 5 errors, the same message in TraceInv, one per conjunct of Inv (related locations
  TraceInv's ensures and that conjunct). The forall statement with an empty body: "Warning:
  Could not find a trigger for this quantifier" on the forall line (warnings fail the checker)
  and Safe's postcondition error; 1 error.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

lemma TraceInv(tr: seq<St>, k: nat)
  requires IsTrace(tr) && k < |tr|
  ensures Inv(tr[k])
{
  if k > 0 {
    // WHY: the induction hypothesis; the step from tr[k - 1] to tr[k] keeps Inv automatically.
    TraceInv(tr, k - 1);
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

/* SKELETON · BugTrace
  1. Plan the run on paper. In the buggy order the sleeper tests cond before it is queued or
     armed. Which waker steps can run between that test and PrepareLate, what does wake_up do
     to a sleeper that is not queued, and what does Schedule then find in armed?
  2. Write the six states of that run as St(...) literals, every field given, each one NextBad
     step after the one before: s0 is Init, the last one has the waker at WDone and asleep
     true.                                                                                  R4
  3. Assert IsTraceBad at the sequence literal of the six states: that puts the witness of the
     `exists` into the proof. Each link is a plain disjunction of steps with no hidden
     parameter, so Dafny checks the links by itself: no per-link assert.                    R4
  Checkpoints (on the solution). The stub (empty body), or the states without the assert: 1
  error, "a postcondition could not be proved on this return path", related location the
  ensures. A wrong state in the list (the last state with queued false), or a skipped state: 1
  error, "assertion might not hold" at the assert, related location the forall of IsTraceBad.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
lemma BugTrace()
  ensures exists tr: seq<St> :: IsTraceBad(tr) && !Safety(tr[|tr| - 1])
// END SPEC
{
  var s0 := St(S0, WSet, false, false, false, false);
  // WHY: the sleeper tests cond before it is queued or armed, and sees false.
  var s1 := St(S1, WSet, false, false, false, false);
  var s2 := St(S1, WWake, true, false, false, false);
  // WHY: wake_up finds the queue empty, so nobody's task state is reset.
  var s3 := St(S1, WDone, true, false, false, false);
  // WHY: prepare_to_wait arms the sleeper after the only wake_up has already run.
  var s4 := St(S2, WDone, true, true, true, false);
  // WHY: schedule() finds armed still true and sleeps; the waker is done.
  var s5 := St(S3, WDone, true, true, true, true);
  assert IsTraceBad([s0, s1, s2, s3, s4, s5]);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Safety is not inductive (R1). Ask what must already hold when Schedule runs, and when
    WakeUp runs, for Safety to survive: that is Inv. Safe is then a trace induction (R2) plus a
    forall statement (R3), as in W1. BugTrace is a run written out (R4).
H2. Inv's conjunct 5 links S2, the waker's pc and armed. A sleeper at S2 tested cond false, so
    by conjunct 3 the waker was still at WSet then; a wake_up that ran later found it queued
    (conjunct 4) and cleared armed, and nothing at S2 sets armed again. TraceInv:
    `if k > 0 { TraceInv(tr, k - 1); }`. Safe: `forall i | 0 <= i < |tr| { TraceInv(tr, i); }`.
    BugTrace: TestFirst, SetCond, WakeUp, PrepareLate, Schedule.
H3. && (s.sleeper == S2 && s.waker == WDone ==> !s.armed)
    var s3 := St(S1, WDone, true, false, false, false);
    var s4 := St(S2, WDone, true, true, true, false);
    var s5 := St(S3, WDone, true, true, true, true);
    assert IsTraceBad([s0, s1, s2, s3, s4, s5]);
*/
