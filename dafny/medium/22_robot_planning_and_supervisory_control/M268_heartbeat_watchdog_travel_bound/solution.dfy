// M268 | A heartbeat watchdog bounds unsupervised travel | 8-12 min | recursive spec functions, fold over an event sequence, induction on a prefix, strengthened induction hypothesis, helper lemma, ghost predicate, {:induction false}, watchdog, runtime assurance, robotics
// GOAL
//   A robot drives along one grid axis under a supervisor that sends heartbeats. A watchdog sits
//   between the planner and the motors: once T = 5 ticks have passed since the last heartbeat it
//   commands velocity 0, and before that it clamps the planner's request v to [-VMax, VMax], with
//   VMax = 3 cells per tick. Time is discrete. An Event is Tick(v) (one tick of motion, the
//   planner requesting velocity v) or Heartbeat. The state St(now, lastHB, x, xHB) holds the tick
//   counter now, the tick lastHB of the last heartbeat, the position x (a cell index, any
//   integer) and xHB, the position at the last heartbeat. Cmd(s, v) is the velocity the watchdog
//   lets through, Step(s, e) applies one event, and Run(evs) is the state after the events evs,
//   starting from St(0, 0, 0, 0). Abs(a) is the absolute value |a|.
//   Prove TravelBound: whatever the planner requests and however the heartbeats are spaced, the
//   robot is never more than VMax * T = 15 cells from where it was at the last heartbeat. The
//   statement is true but not inductive, so prove a stronger helper first. TravelBound is marked
//   {:induction false}: without it Dafny tries an induction of its own and runs out of
//   resources; with it, the only induction is one you write.
//
// GUIDE
//   Entries R1–R3, W1: one per construct. R1, R2 and W1 each have a step to toggle (see the
//   error it fixes); R3 has probes only.
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// Watchdog timeout (ticks) and speed limit (cells per tick).
const T := 5
const VMax := 3

// One tick of motion with the planner's requested velocity v, or a supervisor heartbeat.
datatype Event = Tick(v: int) | Heartbeat

// Tick counter, tick of the last heartbeat, position, position at the last heartbeat.
datatype St = St(now: int, lastHB: int, x: int, xHB: int)

function Abs(a: int): int
{
  if a < 0 then -a else a
}

// The velocity the watchdog lets through: 0 once T ticks have passed since the last heartbeat,
// otherwise v clamped to [-VMax, VMax].
function Cmd(s: St, v: int): int
{
  if s.now - s.lastHB >= T then 0
  else if v > VMax then VMax
  else if v < -VMax then -VMax
  else v
}

// One event. A heartbeat restarts the watchdog's clock and records the current position.
function Step(s: St, e: Event): St
{
  match e
  case Tick(v) => St(s.now + 1, s.lastHB, s.x + Cmd(s, v), s.xHB)
  case Heartbeat => St(s.now, s.now, s.x, s.x)
}

// The state after the events evs, from St(0, 0, 0, 0). It peels off the LAST event.
function Run(evs: seq<Event>): St
{
  if |evs| == 0 then St(0, 0, 0, 0) else Step(Run(evs[..|evs| - 1]), evs[|evs| - 1])
}
// END SPEC

/* SKELETON · TravelBound
  1. Why the direct route fails: TravelBound's statement for evs[..|evs| - 1] does not give it
     for evs. A state with now == lastHB (the watchdog's clock reads 0) but 15 cells from xHB
     satisfies the bound, and one more tick moves it 3 cells further. No reachable state
     looks like that, but the bound alone does not say so.                                    R2
  2. Write a helper outside the spec (here, above TravelBound): a ghost predicate on St, and a
     `lemma {:induction false}` whose ensures is that predicate at Run(evs). The predicate
     bounds the distance Abs(x - xHB) by an expression in the state's fields that every Step
     keeps (R2) and that is at most VMax * T (W1). Choosing it is the exercise; check the
     one-step fact by hand for Tick before the timeout, Tick after it, and Heartbeat.  R2, W1
  3. The helper's body: an induction from the end, as Run is defined: when |evs| > 0, one
     recursive call on evs[..|evs| - 1].                                                  R1, W1
  4. TravelBound calls the helper on evs. The predicate at Run(evs) must then give the bound
     VMax * T with no further step.                                                           W1
  Checkpoints. The stub (empty body): "a postcondition could not be proved on this return
  path" at TravelBound's opening brace, related location its ensures, 1 error. TravelBound by
  its own induction, `if |evs| > 0 { TravelBound(evs[..|evs| - 1]); }`: the same message at
  the `{` of that if, 1 error (step 1). A helper without its recursive call: the same message
  at the helper's `if |evs| > 0 {`, related locations the helper's ensures and the predicate's
  body, 1 error. A helper whose bound is true and inductive but keeps growing as ticks pass:
  the helper verifies, and TravelBound gets the stub's error. TravelBound without the call to
  the helper: the stub's error.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// WHY: TravelBound alone is not inductive (now == lastHB but 15 cells from xHB: one tick
// reaches 18). The watchdog lets the robot move on at most Min(now - lastHB, T) ticks since
// the last heartbeat, so the distance is at most VMax times that.
function Min(a: int, b: int): int
{
  if a <= b then a else b
}

ghost predicate Inv(s: St)
{
  Abs(s.x - s.xHB) <= VMax * Min(s.now - s.lastHB, T)
}

lemma {:induction false} InvRun(evs: seq<Event>)
  ensures Inv(Run(evs))
{
  if |evs| > 0 {
    InvRun(evs[..|evs| - 1]);
  }
}

// BEGIN SPEC
lemma {:induction false} TravelBound(evs: seq<Event>)
  ensures Abs(Run(evs).x - Run(evs).xHB) <= VMax * T
// END SPEC
{
  InvRun(evs);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Inducting on TravelBound itself fails (step 1). Prove a stronger fact about every state
    Run(evs) by induction on the events, as W1_good does for the torch, and then call it, as
    W1_used does (R1, R2, W1).
H2. The stronger fact bounds Abs(x - xHB) by VMax times the ticks of motion the watchdog has
    allowed since the last heartbeat: now - lastHB until that reaches T, then T (R3). Check the
    step by hand: a Tick before the timeout adds at most VMax to the distance and 1 to the tick
    count; a Tick after it adds nothing to either; a Heartbeat makes both 0.
H3. function Min(a: int, b: int): int { if a <= b then a else b }
    ghost predicate Inv(s: St) { Abs(s.x - s.xHB) <= VMax * Min(s.now - s.lastHB, T) }
    lemma {:induction false} InvRun(evs: seq<Event>) ensures Inv(Run(evs)), with the recursive
    call InvRun(evs[..|evs| - 1]) when |evs| > 0. TravelBound's body: InvRun(evs);
*/
