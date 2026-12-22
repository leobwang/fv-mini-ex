// M275 | Causal handlers keep the simulation clock monotone | 15-20 min | inductive invariant, generalizing a lemma, function-typed parameter, multiset membership, decreases on fuel, exists witness with a lambda, discrete-event simulation [R64]
// GOAL
//   A discrete-event simulator jumps from event to event instead of ticking through time. An
//   Event has a time (an integer tick) and an id. The pending events wait in a queue sorted by
//   time (Sorted); Insert is stable: a new event goes behind every event with the same time, so
//   ties are first-in first-out. A state Sim(queue, log) holds the queue and the log: the times
//   of the events handled so far, in handling order. Step(s, h) runs the loop body once: it pops
//   the head e of the queue, appends e.time to the log, and inserts the follow-up events h(e)
//   that the handler h schedules (absolute times); on an empty queue it changes nothing.
//   Run(s, h, fuel) is the state after fuel steps (handlers may schedule forever, so the number
//   of steps is a parameter). Causal(h) says that no handler schedules into the past: every event
//   in h(e) has time >= e.time. The clock of the simulation is the time of the event being
//   handled, so "the clock never goes back" is NonDecreasing(log).
//   Prove Monotone: from a sorted queue and an empty log, with a causal handler, after any number
//   of steps the log is non-decreasing and the queue is sorted. Then prove AcausalBreaks: without
//   Causal it can fail within 2 steps, by exhibiting a queue and a handler. InsertOK and
//   InsertAllOK (insertion keeps the queue sorted, and loses and invents no event) are given,
//   with proofs.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// Something that happens at an integer tick; id tells apart events with the same time.
datatype Event = Event(time: int, id: int)

ghost predicate Sorted(q: seq<Event>)
{
  forall i, j :: 0 <= i < j < |q| ==> q[i].time <= q[j].time
}

ghost predicate NonDecreasing(t: seq<int>)
{
  forall i, j :: 0 <= i < j < |t| ==> t[i] <= t[j]
}

// Stable insertion: e goes behind every queued event with time <= e.time.
function Insert(q: seq<Event>, e: Event): seq<Event>
{
  if q == [] then [e]
  else if q[0].time <= e.time then [q[0]] + Insert(q[1..], e)
  else [e] + q
}

// Insert the events xs one after the other, xs[0] first.
function InsertAll(q: seq<Event>, xs: seq<Event>): seq<Event>
  decreases |xs|
{
  if xs == [] then q else InsertAll(Insert(q, xs[0]), xs[1..])
}

// Given: one insertion keeps the queue sorted and adds exactly e.
lemma InsertOK(q: seq<Event>, e: Event)
  requires Sorted(q)
  ensures Sorted(Insert(q, e))
  ensures multiset(Insert(q, e)) == multiset(q) + multiset{e}
{
  if q != [] {
    assert q == [q[0]] + q[1..];
    if q[0].time <= e.time {
      var r := Insert(q[1..], e);
      InsertOK(q[1..], e);
      forall k | 0 <= k < |r| ensures q[0].time <= r[k].time {
        assert r[k] in multiset(r);
      }
    }
  }
}

// Given: so does a whole list of insertions.
lemma InsertAllOK(q: seq<Event>, xs: seq<Event>)
  requires Sorted(q)
  ensures Sorted(InsertAll(q, xs))
  ensures multiset(InsertAll(q, xs)) == multiset(q) + multiset(xs)
  decreases |xs|
{
  if xs != [] {
    assert xs == [xs[0]] + xs[1..];
    InsertOK(q, xs[0]);
    InsertAllOK(Insert(q, xs[0]), xs[1..]);
  }
}

// A handler maps the event being handled to the follow-up events it schedules.
ghost predicate Causal(h: Event -> seq<Event>)
{
  forall e: Event, x: Event :: x in h(e) ==> x.time >= e.time
}

// queue: the pending events. log: the times of the events handled so far.
datatype Sim = Sim(queue: seq<Event>, log: seq<int>)

// One pass of the event loop.
function Step(s: Sim, h: Event -> seq<Event>): Sim
{
  if s.queue == [] then s
  else
    var e := s.queue[0];
    Sim(InsertAll(s.queue[1..], h(e)), s.log + [e.time])
}

function Run(s: Sim, h: Event -> seq<Event>, fuel: nat): Sim
  decreases fuel
{
  if fuel == 0 then s else Run(Step(s, h), h, fuel - 1)
}
// END SPEC

/* SKELETON · Monotone
  1. Monotone cannot be proved by induction as it stands: it is about runs that start with an
     empty log, and after one step the log is [q[0].time]. Monotone at the next queue says
     nothing about how the rest of the run fits behind that entry.                             R4
  2. So write a lemma of your own, outside the spec regions (after Monotone's body, say): for
     every state s that satisfies an invariant Inv, Run(s, h, fuel) satisfies Inv too (your own
     ghost predicate on Sim, or its conjuncts written out). Two of Inv's conjuncts are
     Monotone's conclusions: the queue is sorted, the log is non-decreasing. They are not kept
     by themselves, because a step appends the head's time to the log. The third links the two
     halves of the state: what does the clock promise about the logged times and the pending
     ones? Write it with indexes, like Sorted.                                             R4, W1
  3. Its body: induction on fuel. Under if fuel > 0, call the lemma at Step(s, h) and fuel - 1.
     Step(s, h) is not a part of s, so the lemma needs its own decreases clause.               R3
  4. The call's requires is "Step(s, h) satisfies Inv". On an empty queue the step changes
     nothing. Otherwise let e be the head:
       the new queue is sorted:      a call of InsertAllOK at the arguments that Step uses;
       the new log is in order:      from the link, no step;
       the link for the new state:   nothing in the new queue is earlier than e. Its events are
         the old ones (sorted behind e) and those in h(e) (Causal), rearranged: InsertAllOK's
         multiset equation and one membership assert, inside a forall statement.       R1, R2, W1
  5. Monotone's body: one call of your lemma at the start state Sim(q, []). With an empty log
     the link holds trivially.                                                             R4, W1
  Checkpoints. The empty body (the stub): two errors, "a postcondition could not be proved on
  this return path", one per ensures. In your lemma, each of these gives one error. No link in
  Inv: "a precondition for this call could not be proved" at the recursive call, related
  location NonDecreasing. No decreases clause: "cannot prove termination; try supplying a
  decreases clause". No membership assert: "possible violation of postcondition of forall
  statement". No forall statement at all: the precondition error, related location the link.
  Without the InsertAllOK call: two errors, the forall one and the precondition one (related
  location Sorted). Without the recursive call it still verifies: Dafny's automatic induction
  makes that call for you, as long as the decreases clause is there.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma Monotone(q: seq<Event>, h: Event -> seq<Event>, fuel: nat)
  requires Sorted(q) && Causal(h)
  ensures NonDecreasing(Run(Sim(q, []), h, fuel).log)
  ensures Sorted(Run(Sim(q, []), h, fuel).queue)
// END SPEC
{
  RunOK(Sim(q, []), h, fuel);
}

// The clock invariant: nothing pending is earlier than anything logged.
ghost predicate Inv(s: Sim)
{
  Sorted(s.queue) && NonDecreasing(s.log) &&
  forall i, j :: 0 <= i < |s.log| && 0 <= j < |s.queue| ==> s.log[i] <= s.queue[j].time
}

lemma RunOK(s: Sim, h: Event -> seq<Event>, fuel: nat)
  requires Causal(h) && Inv(s)
  ensures Inv(Run(s, h, fuel))
  decreases fuel
{
  if fuel > 0 {
    if s.queue != [] {
      var e, q' := s.queue[0], Step(s, h).queue;
      InsertAllOK(s.queue[1..], h(e));
      // WHY: q' is a rearrangement of old events and h(e), so the bound moves by membership.
      forall j | 0 <= j < |q'| ensures e.time <= q'[j].time {
        assert q'[j] in multiset(q');
      }
    }
    RunOK(Step(s, h), h, fuel - 1);
  }
}

/* SKELETON · AcausalBreaks
  1. A witness is a queue and a handler. The queue: one event is enough. The handler: a lambda
     (an unnamed function), (e: Event) => [ … ], that schedules one follow-up event earlier
     than e.                                                                                   R5
  2. Name both, then assert the state after one step, Step(Sim(q, []), h) == Sim(…), with the
     concrete queue and log written out: the verifier does not unfold two steps with their
     insertions by itself.                                                                     W2
  3. Name the log after 2 steps and assert that its entry 0 is greater than its entry 1. That
     refutes NonDecreasing, and mentions the term the exists speaks about.                 R5, W2
  Checkpoints. The empty body (the stub), and the two var lines alone: one error, "a
  postcondition could not be proved on this return path". Without step 2: that error, plus
  "assertion might not hold" and "index out of range" at step 3. With step 3 written as
  assert log == [5, 4]; (for an event at time 5): the assert passes, the postcondition error
  stays. With a causal handler (follow-up at e.time, and step 2 adjusted to it): "assertion might
  not hold" at step 3.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma AcausalBreaks()
  ensures exists q: seq<Event>, h: Event -> seq<Event> ::
    Sorted(q) && !NonDecreasing(Run(Sim(q, []), h, 2).log)
// END SPEC
{
  var q := [Event(5, 1)];
  var h := (e: Event) => [Event(e.time - 1, 2)];
  assert Step(Sim(q, []), h) == Sim([Event(4, 2)], [5]);
  var log := Run(Sim(q, []), h, 2).log;
  assert log[0] > log[1];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Simulate two steps by hand and look at the state, not only at the log: which fact about the
    log and the queue makes it safe to append the head's time? An empty log hides that fact, so
    state it for every Sim (R4), the way W1's Fresh links done and todo.
H2. Inv(s): the queue is sorted, the log is non-decreasing, and no logged time is later than a
    pending event's time. Prove "Inv(s) and Causal(h) ==> Inv(Run(s, h, fuel))" by induction on
    fuel (R3). For one step, call InsertAllOK, then show that every event of the new queue has
    time >= the popped event's, by membership in its multiset (R2). For AcausalBreaks, one event
    at time 5 and a handler that schedules at e.time - 1 log 5, then 4 (R5, W2).
H3. The link: forall i, j :: 0 <= i < |s.log| && 0 <= j < |s.queue| ==> s.log[i] <= s.queue[j].time
    lemma RunOK(s: Sim, h: Event -> seq<Event>, fuel: nat)
      requires Causal(h) && Inv(s)  ensures Inv(Run(s, h, fuel))  decreases fuel
    Its step, when s.queue != [], with e := s.queue[0]: first InsertAllOK(s.queue[1..], h(e));
    then a forall statement over the indexes of the new queue, built like R2's, with e.time as
    the lower bound. The recursive call comes after both.
    AcausalBreaks: var q := [Event(5, 1)]; var h := (e: Event) => [Event(e.time - 1, 2)];
    then W2's two asserts for this q and h: the state after one step, and two entries of the log
    after two steps.
*/
