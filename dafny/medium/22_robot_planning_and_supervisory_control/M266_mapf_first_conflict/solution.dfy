// M266 | First conflict between two agents' plans | 8-12 min | wait-at-goal positions, nat-bound quantifiers, early return, infinite-horizon argument, Option result, robotics
// GOAL
//   Two robots share a grid (multi-agent path finding, MAPF). A cell is Cell(r, c) (row r,
//   column c, any integers). An agent's plan is p: seq<Cell> with |p| >= 1: p[t] is its cell at
//   tick t (t = 0, 1, 2, ...; a tick is one time step). When the plan ends, the agent waits at its
//   goal p[|p| - 1] forever: Pos(p, t) is p[t] for t < |p| and p[|p| - 1] after that.
//   ConflictAt(a, b, t): at tick t the agents with plans a and b collide, either a vertex conflict
//   (the same cell at tick t) or a swap conflict (they trade cells between ticks t and t + 1).
//   Write FirstConflict: return Some(t) when t is the first tick with a conflict, and None when
//   the agents never conflict, at ANY tick t >= 0, including all the ticks after both plans end.
//   Option<T> is None or Some(value). Pos and ConflictAt are ordinary functions: code may call them.
//
// GUIDE
//   Entries R1–R2, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · FirstConflict
  1. The horizon h: the length of the longer plan. From tick h - 1 on, both agents wait at their
     goals, so every tick u >= h - 1 looks the same to ConflictAt (even its tick u + 1).      R2
  2. One loop: for i := 0 to h, with one invariant: the second conjunct of the Some
     postcondition (no conflict before r.value) with r.value replaced by i, that is, no
     conflict at any tick before i. Bind the tick as u: nat.                                 R1, W1
  3. In the body: return Some(i) if ConflictAt(a, b, i). That return needs no proof step:
     the invariant gives "no conflict before i", the test gives "a conflict at i".           R1, W1
  4. After the loop the invariant covers the ticks u < h only. One step makes the verifier
     use it at the horizon tick h - 1, which settles every later tick; then return None.     R2, W1
  Checkpoints. Without the step of 4: "a postcondition could not be proved on this return
  path" at `return None;`, related location the None postcondition. Looping to h - 1 instead
  of h: "assertion might not hold" on the step of 4 (tick h - 1 was never checked). Taking h
  as the SHORTER plan's length: the step passes (it is about that h), and `return None;` gets
  the postcondition error of the first checkpoint. Without the invariant: three errors, "a
  postcondition could not be proved on this return path" at `return Some(i)` (related
  location: the "no conflict before" part of the Some postcondition), "assertion might not
  hold" on the step of 4, and the postcondition error at `return None;`. Writing the invariant
  with an untyped `forall u ::`: "value does not satisfy the subset constraints of 'nat'" at
  the argument u of ConflictAt, and "this loop invariant could not be proved on entry".
  Without the test in 3: "this invariant could not be proved to be maintained by the loop".
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
// A grid cell: row r, column c.
datatype Cell = Cell(r: int, c: int)

// An optional result: None, or Some(value).
datatype Option<T> = None | Some(value: T)

// Wait-at-goal: the cell of the agent with plan p at tick t; after its plan ends it stays at
// its goal p[|p| - 1] forever.
function Pos(p: seq<Cell>, t: nat): Cell
  requires |p| >= 1
{
  if t < |p| then p[t] else p[|p| - 1]
}

// The agents with plans a and b conflict at tick t: a vertex conflict (the same cell at t) or
// a swap conflict (they trade cells between t and t + 1).
predicate ConflictAt(a: seq<Cell>, b: seq<Cell>, t: nat)
  requires |a| >= 1 && |b| >= 1
{
  Pos(a, t) == Pos(b, t) || (Pos(a, t) == Pos(b, t + 1) && Pos(a, t + 1) == Pos(b, t))
}

method FirstConflict(a: seq<Cell>, b: seq<Cell>) returns (r: Option<nat>)
  requires |a| >= 1 && |b| >= 1
  ensures r.None? ==> forall u: nat :: !ConflictAt(a, b, u)
  ensures r.Some? ==> ConflictAt(a, b, r.value) && forall u: nat :: u < r.value ==> !ConflictAt(a, b, u)
// END SPEC
{
  var h := if |a| < |b| then |b| else |a|;
  for i := 0 to h
    invariant forall u: nat :: u < i ==> !ConflictAt(a, b, u)
  {
    if ConflictAt(a, b, i) { return Some(i); }
  }
  // WHY: the invariant covers u < h only; from tick h - 1 on both agents are parked, so
  // mentioning tick h - 1 lets the verifier settle every later tick.
  assert !ConflictAt(a, b, h - 1);
  return None;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Scan the ticks 0, 1, ... and return Some(i) at the first conflict, as W1 does with its
    setpoints. The scan must end somewhere: after the longer plan ends nothing changes (R2).
H2. One invariant, "no conflict before i", typed u: nat (R1). The loop runs to the longer
    plan's length h, and after it one assert at the horizon tick h - 1 turns "every u < h" into
    "every u" (R2, as at the end of W1).
H3. var h := if |a| < |b| then |b| else |a|;
    invariant forall u: nat :: u < i ==> !ConflictAt(a, b, u)
    (after the loop: assert !ConflictAt(a, b, h - 1);)
*/
