// H155 | An event-driven single-server queue simulator agrees with Lindley's recursion | 45-75 min | inductive invariant design, state machine, guarded actions, induction over a trace, trigger terms, forall statement, sortedness, ghost function, milestones, queueing, discrete-event simulation
// GOAL
//   One server handles jobs one at a time, first come first served. Every service takes S = 5
//   ticks. The input log a holds the arrival times (integer ticks, not negative, in order), a[k]
//   for job k. There are two ways to say when job k leaves.
//   The analytic model is Lindley's recursion: job k starts at the later of its arrival and the
//   departure of job k - 1, and leaves S ticks later. Dep(a, k) is that departure time, and
//   Deps(a, n) lists the first n of them.
//   The simulator is discrete-event: it does not tick through time, its clock jumps from event to
//   event. Its state St holds the clock (the time of the last event handled), arrived and done (how
//   many jobs have arrived and have left so far), busy (a job is in service), free (the tick at
//   which that service ends) and log (the departure times recorded so far). The jobs that wait are
//   those that have arrived and are neither done nor in service. There are two events, and the
//   earlier one is always handled first. Arrive: the next job arrives. An idle server starts it at
//   once, otherwise it waits. Depart: the current service ends. Its time is logged, and the server
//   starts the next waiting job or goes idle. On a tie the departure goes first. So in every
//   unfinished state exactly one of the two is enabled, and the simulator has no choice.
//   Trace(a, t) says that t lists the states of one run from the start state Init(), one event
//   after the other; it may stop anywhere. Finished: all jobs have arrived and the server is idle.
//   Prove SimMatchesLindley: in every state of every run, the log is exactly the model's first done
//   departure times, and all |a| of them when the run is finished (Safe); and the clock never goes
//   back. It is a safety claim: it does not say that a run gets to the end.
//   Safe is not kept by an event on its own, so the proof goes through an invariant Inv that you
//   design. Inv is a hole outside the spec. The five lemmas after it are MILESTONES over it.
//
// GUIDE
//   Entries R1–R7, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Inv and SimMatchesLindley below each have a SKELETON: the order in which those entries are
//   used.

// BEGIN SPEC
const S: int := 5  // ticks that one service takes

function Max(x: int, y: int): int { if x >= y then x else y }

// The input log: a[k] is the tick at which job k arrives.
ghost predicate Arrivals(a: seq<int>)
{
  && (forall i :: 0 <= i < |a| ==> 0 <= a[i])
  && (forall i, j :: 0 <= i < j < |a| ==> a[i] <= a[j])
}

// The analytic model: departure time of job k (Lindley's recursion).
ghost function Dep(a: seq<int>, k: nat): int
  requires k < |a|
{
  if k == 0 then a[0] + S else Max(a[k], Dep(a, k - 1)) + S
}

// The first n departure times.
ghost function Deps(a: seq<int>, n: nat): seq<int>
  requires n <= |a|
{
  seq(n, k requires 0 <= k < n => Dep(a, k))
}

// The simulator's state. free is the tick at which the current service ends; it means nothing
// while the server is idle.
datatype St = St(clock: int, arrived: nat, done: nat, busy: bool, free: int, log: seq<int>)

function Init(): St { St(0, 0, 0, false, 0, []) }

// The next event is an arrival: it is strictly earlier than the end of the current service.
predicate CanArrive(a: seq<int>, s: St)
{
  s.arrived < |a| && (!s.busy || a[s.arrived] < s.free)
}

// Handle it: an idle server starts on the job at once, otherwise the job waits.
function Arrive(a: seq<int>, s: St): St
  requires CanArrive(a, s)
{
  var t := a[s.arrived];
  if s.busy then s.(clock := t, arrived := s.arrived + 1)
  else s.(clock := t, arrived := s.arrived + 1, busy := true, free := t + S)
}

// The next event is a departure: no arrival is strictly earlier.
predicate CanDepart(a: seq<int>, s: St)
{
  s.busy && (s.arrived >= |a| || s.free <= a[s.arrived])
}

// Handle it: log the departure, then start on the next waiting job, or go idle.
function Depart(a: seq<int>, s: St): St
  requires CanDepart(a, s)
{
  var s' := s.(clock := s.free, done := s.done + 1, log := s.log + [s.free]);
  if s.done + 1 < s.arrived then s'.(free := s.free + S) else s'.(busy := false)
}

ghost predicate Next(a: seq<int>, s: St, s': St)
{
  || (CanArrive(a, s) && s' == Arrive(a, s))
  || (CanDepart(a, s) && s' == Depart(a, s))
}

// The states of one run, from the start, one event after the other.
ghost predicate Trace(a: seq<int>, t: seq<St>)
{
  |t| > 0 && t[0] == Init() && forall i :: 0 <= i < |t| - 1 ==> Next(a, t[i], t[i + 1])
}

ghost predicate Finished(a: seq<int>, s: St) { s.arrived == |a| && !s.busy }

// The log is a prefix of the model's departure times, and at the end it is all of them.
ghost predicate Safe(a: seq<int>, s: St)
{
  && s.done <= |a|
  && s.log == Deps(a, s.done)
  && (Finished(a, s) ==> s.log == Deps(a, |a|))
}
// END SPEC

/* SKELETON · Inv
  Inv is a hole outside the spec: any Inv that makes the milestones and SimMatchesLindley go
  through is fine. Write it as conjuncts, && one per line. With a right Inv the first four
  milestones verify with empty bodies, so the work is to find the lines. Start from Safe, read
  which event fails to keep it, and add what is missing (R1). The solution has eight lines. Their
  roles, in an order in which each line is well-formed:
  1. The two counters are in order, and neither is above |a|.                                  R2
  2. When the server is busy, in terms of the two counters.                                    R2
  3. What Safe says about the recorded log.
  4. What free is while the server is busy, in terms of the model.                         R1, R2
  5. to 8. Where the clock is. Safe says nothing about it, and both events move it. Four times
     matter, one line each: (5) the end of the current service, (6) the latest arrival, (7) the
     next arrival, (8) the latest departure, in terms of the model. For each, find out on which
     side of the clock it always is, and which event needs to know that.                   R3, R4
  Lines 4 to 8 each need a guard in front, for the states in which the time they speak of does not
  exist. Which states those are is for you to find.
  Checkpoints. The message is "a postcondition could not be proved on this return path" unless
  another one is quoted. The related location names the line that broke, not the line that is
  missing. All counts are for the solution with one change. Two first tries in place of its Inv:
    Inv = true: five errors. ArriveInv and DepartInv at the clock, InvSafe at each line of Safe.
    Inv = Safe(a, s): four errors. ArriveInv at the clock; DepartInv at the clock, at
      s.done <= |a| and at s.log == Deps(a, s.done).
  And one line taken out of its Inv:
    without 1: six errors, the first "function precondition could not be proved", on line 3;
    without 2: four errors, the first the same message, on line 4;
    without 3: one error, InvSafe, at Safe's line about the log;
    without 4: two errors, DepartInv, at lines 3 and 8;
    without 5: three errors, DepartInv, at lines 4 and 6 and at the clock;
    without 6: one error, DepartInv, at line 4;
    without 7: two errors, ArriveInv, at line 4 and at the clock;
    without 8: one error, ArriveInv, at line 4.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/
ghost predicate Inv(a: seq<int>, s: St)
{
  && s.done <= s.arrived <= |a|
  && (s.busy <==> s.done < s.arrived)
  && s.log == Deps(a, s.done)
  && (s.busy ==> s.free == Dep(a, s.done))
  && (s.busy ==> s.clock <= s.free)
  && (s.arrived > 0 ==> a[s.arrived - 1] <= s.clock)
  && (s.arrived < |a| ==> s.clock <= a[s.arrived])
  && (!s.busy && s.done > 0 ==> Dep(a, s.done - 1) <= s.clock)
}

// MILESTONE (optional: change or delete)
// The start state satisfies Inv.
lemma InitInv(a: seq<int>)
  requires Arrivals(a)
  ensures Inv(a, Init())
{
}

// MILESTONE (optional: change or delete)
// An arrival keeps Inv, and the clock does not go back.
lemma ArriveInv(a: seq<int>, s: St)
  requires Arrivals(a) && Inv(a, s) && CanArrive(a, s)
  ensures Inv(a, Arrive(a, s))
  ensures s.clock <= Arrive(a, s).clock
{
}

// MILESTONE (optional: change or delete)
// A departure keeps Inv, and the clock does not go back.
lemma DepartInv(a: seq<int>, s: St)
  requires Arrivals(a) && Inv(a, s) && CanDepart(a, s)
  ensures Inv(a, Depart(a, s))
  ensures s.clock <= Depart(a, s).clock
{
}

// MILESTONE (optional: change or delete)
// Inv gives Safe.
lemma InvSafe(a: seq<int>, s: St)
  requires Inv(a, s)
  ensures Safe(a, s)
{
}

// MILESTONE (optional: change or delete)
// Every state of a run satisfies Inv, and no earlier state has a later clock.
lemma InvAt(a: seq<int>, t: seq<St>, k: nat)
  requires Arrivals(a) && Trace(a, t) && k < |t|
  ensures Inv(a, t[k])
  ensures forall i :: 0 <= i <= k ==> t[i].clock <= t[k].clock
{
  if k == 0 {
    InitInv(a);
  } else {
    InvAt(a, t, k - 1);
    // WHY: DepartInv requires CanDepart. Its call mentions t[k - 1] alone, so Trace's forall is not
    // used for this step, and the else branch would not know that the other guard holds.
    assert Next(a, t[k - 1], t[k]);
    if CanArrive(a, t[k - 1]) {
      ArriveInv(a, t[k - 1]);
    } else {
      DepartInv(a, t[k - 1]);
    }
  }
}

/* SKELETON · SimMatchesLindley
  The milestones are the plan: Inv holds at the start, each event keeps it, it gives Safe, and so
  every state of a run is Safe. Prove them, or your own versions of them.
  1. InitInv, ArriveInv, DepartInv, InvSafe: nothing to write once Inv is right.
  2. InvAt: induction on k. At k == 0 the state is Init(): InitInv. For k > 0, first call InvAt at
     k - 1.                                                                                R6, W1
  3. The state t[k] comes from t[k - 1] by one event, and Trace says so. Step 4 calls a milestone
     that requires an event's guard at t[k - 1], and such a call mentions t[k - 1] alone. Assert
     Next for the two states: it says that one of the two guards holds.                    R5, W1
  4. Which event was it? Split on one of the two guards; Next leaves the other event for the
     other side. Call that event's milestone at t[k - 1].                                      W1
  5. SimMatchesLindley: InvAt speaks about one k, the goal about all of them. A forall statement
     over k, with InvAt and then InvSafe in its body. Give it both conclusions as ensures.     R7
  Checkpoints. The stub as given (Inv still true, empty bodies): eight errors, all "a
  postcondition could not be proved on this return path": ArriveInv 1, DepartInv 1, InvSafe 3,
  InvAt 1, SimMatchesLindley 2. InitInv already verifies, because any lemma that ensures true
  does. The rest are each one change to the solution. InvAt with an empty body: five errors, the
  same message. Without the recursive call: five errors, one of that kind and four times "a
  precondition for this call could not be proved" at the ArriveInv call. Without the assert of
  Next: one error, that precondition message at the DepartInv call, related location CanDepart's
  body. SimMatchesLindley with an empty body, or with InvAt and InvSafe called only at the last
  index: the postcondition message twice, once per ensures. Without the InvAt call: five errors,
  "possible violation of postcondition of forall statement" once and the precondition message
  four times, at the InvSafe call.
  These calls can be left out and it still verifies, because the verifier redoes the proofs from
  the definitions: InitInv, ArriveInv, DepartInv (with their split) and InvSafe. Without the split
  the assert of step 3 is not needed either: the call at k - 1 and the goal mention both states,
  and the assert is there only to give DepartInv its guard. What is left is the call of InvAt at
  k - 1, and in SimMatchesLindley the forall statement with InvAt. Keep the longer proof: with it
  an error shows which event is at fault.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma SimMatchesLindley(a: seq<int>, t: seq<St>)
  requires Arrivals(a) && Trace(a, t)
  ensures forall k :: 0 <= k < |t| ==> Safe(a, t[k])
  ensures forall i, k :: 0 <= i <= k < |t| ==> t[i].clock <= t[k].clock
// END SPEC
{
  forall k | 0 <= k < |t|
    ensures Safe(a, t[k])
    ensures forall i :: 0 <= i <= k ==> t[i].clock <= t[k].clock
  {
    InvAt(a, t, k);
    InvSafe(a, t[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run the simulator by hand on a = [0, 2, 5, 20] and write down every state (the cheatsheet has
    the table). For each event, ask which facts its new state depends on: Depart logs free, so
    what is free (R1)? A new service starts at free or at a[arrived]: why is that the later one
    of Lindley's two times (R4)? Each answer is a line of Inv, and each line has to be kept by
    both events. The guards say which event is earlier, and that is what keeps the lines about
    the clock (R3).
H2. While the server is busy, done < arrived and free == Dep(a, done). When Depart starts job
    done + 1, its arrival a[done + 1] must be at most free. It has arrived, so sortedness gives
    a[done + 1] <= a[arrived - 1]; add that a[arrived - 1] <= clock and that clock <= free (R4).
    When Arrive starts a job on an idle server, the previous departure Dep(a, done - 1) must be at
    most a[arrived]: put the clock between the two. That gives all eight lines. InvAt is W1, with
    Inv for Ahead and Next for Move; SimMatchesLindley is R7.
H3. Lines 1 to 3:  s.done <= s.arrived <= |a|   s.busy <==> s.done < s.arrived
                   s.log == Deps(a, s.done)
    Lines 4 to 6:  s.busy ==> s.free == Dep(a, s.done)   s.busy ==> s.clock <= s.free
                   s.arrived > 0 ==> a[s.arrived - 1] <= s.clock
    Line 7 is line 6's counterpart for a[s.arrived], with the guard s.arrived < |a|. Line 8 bounds
    Dep(a, s.done - 1) by the clock, with the guard !s.busy && s.done > 0 (s.done > 0 alone
    also works).
    InvAt, for k > 0:  InvAt(a, t, k - 1);  assert Next(a, t[k - 1], t[k]);  then
    if CanArrive(a, t[k - 1]) { … } else { … }, one milestone call on each side.
    SimMatchesLindley:  forall k | 0 <= k < |t| ensures … ensures … { InvAt(a, t, k); … }
*/
