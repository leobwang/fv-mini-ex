// E142 | Fixed-timestep accumulator with a spiral-of-death clamp | 2-3 min | two out-parameters, / and % by a constant, if statement, clamping, physics step, game loop [R61]
// GOAL
//   A game draws frames at an uneven rate, but its physics must advance in equal steps of DT
//   milliseconds (ms). So each frame does this: add the frame's duration ft to acc (the
//   accumulator: real time that has passed but is not simulated yet), run as many whole steps
//   as fit, and keep the rest for the next frame. Time is an integer number of ms, never a float.
//   A step costs time to compute. If one frame ran too many, the next frame would be longer and
//   need even more: the "spiral of death". So one frame runs at most MAXSTEPS steps (the clamp),
//   and the time that is then left over, the backlog, is dropped.
//   Write Advance(acc, ft): steps is the number of physics steps this frame runs, acc2 the new
//   accumulator. The ensures say, in order: both results are in range; the physics never runs
//   ahead of real time; no time is lost while the total acc + ft is below MAXSTEPS + 1 steps;
//   from there on the frame runs exactly MAXSTEPS steps. In that last case any acc2 in 0 .. DT - 1
//   is accepted: keeping the total's remainder and resetting to 0 are both used in practice.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Advance
  1. The time to account for is the old accumulator plus this frame's duration. Name it
     (var total := …), because both results come from it.
  2. Split the total into whole steps of DT and a remainder, one for each out-parameter.
     The remainder is in 0 .. DT - 1, and nothing is lost.                                  R1
  3. Clamp: if there are more than MAXSTEPS steps, make it MAXSTEPS. Leave acc2 alone, or
     reset it to 0.                                                                         R2, W1
  No loop, no invariant and no assert is needed.
  Checkpoints. All are "a postcondition could not be proved on this return path", one error
  each; what differs is the clause in "Related location". Steps 1–2 without the clamp: the
  first ensures, at steps <= MAXSTEPS. Splitting ft alone (the old accumulator forgotten):
  the third ensures, … ==> steps * DT + acc2 == acc + ft. The clamp with
  acc2 := total - MAXSTEPS * DT (the backlog kept): the first ensures, at acc2 < DT.
  Try them on a copy of this file: `tools/check-file <copy>`.
*/

// BEGIN SPEC
const DT: int := 16        // ms per physics step
const MAXSTEPS: int := 5   // most physics steps in one frame

method Advance(acc: int, ft: int) returns (steps: int, acc2: int)
  requires 0 <= acc < DT && ft >= 0
  ensures 0 <= steps <= MAXSTEPS && 0 <= acc2 < DT
  ensures steps * DT + acc2 <= acc + ft
  ensures acc + ft < (MAXSTEPS + 1) * DT ==> steps * DT + acc2 == acc + ft
  ensures acc + ft >= (MAXSTEPS + 1) * DT ==> steps == MAXSTEPS
// END SPEC
{
  var total := acc + ft;
  steps, acc2 := total / DT, total % DT;
  if steps > MAXSTEPS { steps := MAXSTEPS; }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Forget the clamp first. How many whole steps of DT fit into acc + ft, and what is left over?
    One operator answers each question (R1).
H2. With total = acc + ft, the quotient by DT is steps and the remainder is acc2. Then one if
    statement lowers steps to MAXSTEPS when it is too big (R2). W1 does both on a kitchen scale.
H3. steps, acc2 := total / DT, total % DT;   then the clamp: if steps > MAXSTEPS { … }
*/
