// M275 | Bounded particle: no overflow over any number of steps | 10-15 min | signed >> as floor division (bit_vector), overflow bounds from a preserved wf, reflection, &mut struct with old/final, state after a prefix (take, drop_last)
// GOAL
//   The innermost loop of a physics engine, in one dimension: a particle moves between two walls.
//   Time is discrete; one step is dt = 1/16 s. All numbers are Q16.16 fixed point in an i32: the
//   integer n stands for n / 0x1_0000. The particle has a position x (metres) with
//   -ARENA <= x <= ARENA (walls at -1000 m and 1000 m) and a velocity v (m/s) with
//   -V_MAX <= v <= V_MAX (64 m/s). These two ranges are the predicate wf ("well formed").
//   One step with acceleration a (m/s^2, -A_MAX <= a <= A_MAX, 8 m/s^2) is the spec fn `next`:
//     v1 = v + a / 16, cut to -V_MAX ..= V_MAX            the velocity first,
//     x1 = x + v1 / 16                                    then the position, with the NEW velocity
//                                                         (the "semi-implicit Euler" method);
//     if x1 lies beyond a wall, the particle bounces: x1 is mirrored at that wall and v1 changes sign.
//   `/` in spec code rounds down: -1 / 16 == -1.
//   Implement two functions, each exactly as its spec says and without any i32 overflow:
//     step       one step, `next`. It keeps wf.
//     simulate   one step per entry of acc, for a Vec of any length. `run` is the spec: the state
//                after the accelerations acc[0], acc[1], …, in that order.
//   Example: x = 999.5 m, v = 16 m/s, a = 0: x1 = 1000.5 m is beyond the wall at 1000 m, so the step
//   ends at x = 999.5 m with v = -16 m/s.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// Limits, in Q16.16: one unit is 1/0x1_0000.
const ARENA: i32 = 0x3E8_0000;  // the walls are at x = -ARENA and x = ARENA: 1000 m
const V_MAX: i32 = 0x40_0000;   // largest |v|: 64 m/s
const A_MAX: i32 = 0x8_0000;    // largest |a|: 8 m/s^2

struct Particle {
    x: i32,
    v: i32,
}

// The same two numbers as unbounded integers: the spec's arithmetic never overflows.
struct State {
    x: int,
    v: int,
}

impl Particle {
    spec fn wf(self) -> bool {
        &&& -ARENA <= self.x <= ARENA
        &&& -V_MAX <= self.v <= V_MAX
    }

    spec fn state(self) -> State {
        State { x: self.x as int, v: self.v as int }
    }
}

// x, or the nearer end of lo ..= hi when x lies outside it.
spec fn clamp(x: int, lo: int, hi: int) -> int {
    if x < lo { lo } else if x > hi { hi } else { x }
}

// One step of dt = 1/16 s with acceleration a. The division rounds down.
spec fn next(s: State, a: int) -> State {
    let v1 = clamp(s.v + a / 16, -V_MAX, V_MAX as int);
    let x1 = s.x + v1 / 16;
    if x1 > ARENA {
        State { x: 2 * ARENA - x1, v: -v1 }   // mirrored at the wall ARENA
    } else if x1 < -ARENA {
        State { x: -2 * ARENA - x1, v: -v1 }  // mirrored at the wall -ARENA
    } else {
        State { x: x1, v: v1 }
    }
}

// The state after one step per entry of acc, starting from s.
spec fn run(s: State, acc: Seq<i32>) -> State
    decreases acc.len(),
{
    if acc.len() == 0 { s } else { next(run(s, acc.drop_last()), acc.last() as int) }
}
// END SPEC

/* SKELETON · step
  1. The new velocity: v + a / 16, where the division must round down. Shift, and tell the
     verifier what the shift means.                                                             R1
     The addition fits in an i32: wf bounds v, and |a / 16| <= A_MAX / 16.                      R2
  2. Cut it to -V_MAX ..= V_MAX. Every line below uses this cut value, v1.
  3. The new position: x + v1 / 16, with a second shift fact, now about v1.                 R1, R2
  4. Three cases, as in `next`: beyond ARENA, beyond -ARENA, or between the walls. Store x and v
     in each. One mirroring is enough: a step moves the particle by at most V_MAX / 16 (4 m),
     and the arena is 2 * ARENA (2000 m) long. The verifier finds this by itself.               R3
  5. Nothing more: both ensures clauses are then known.                                         R4
  Checkpoints.
  - Without the shift fact in step 1 or in step 3: "possible arithmetic underflow/overflow" on the
    addition that uses that shift, and "postcondition not satisfied" on the final(p).state() clause.
  - With `/ 16` in place of a shift: "postcondition not satisfied" on the final(p).state() clause, and
    no overflow error.
  - Without the cut of step 2: "postcondition not satisfied" on both clauses.
  - The particle stopped at the wall (x = ARENA) and not mirrored: "postcondition not satisfied" on
    the final(p).state() clause, with ✘ on .x only in the tree. The sign of v not changed: ✘ on .v
    only.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn step(p: &mut Particle, a: i32)
    requires
        old(p).wf(),
        -A_MAX <= a <= A_MAX,
    ensures
        final(p).state() == next(old(p).state(), a as int),
        final(p).wf(),
// END SPEC
{
    assert((a >> 4) == a / 16) by (bit_vector);
    let v0 = p.v + (a >> 4);
    let v1 = if v0 < -V_MAX { -V_MAX } else if v0 > V_MAX { V_MAX } else { v0 };
    assert((v1 >> 4) == v1 / 16) by (bit_vector);
    let x1 = p.x + (v1 >> 4);
    if x1 > ARENA {
        p.x = 2 * ARENA - x1;
        p.v = -v1;
    } else if x1 < -ARENA {
        p.x = -2 * ARENA - x1;
        p.v = -v1;
    } else {
        p.x = x1;
        p.v = v1;
    }
}

/* SKELETON · simulate
  1. One loop, for i in 0..acc.len(), with one call of step per pass.                           W2
  2. Invariants:
       every entry of acc is in range     restated from `requires`                              R5
       p.wf()                             step needs it, and keeps it: this is why the number
                                          of steps does not matter                              R4
       p.state() == run(…, …)             where the particle is after the first i entries       W2
  3. In the body: relate the first i + 1 entries without their last one to the first i.         R6
  4. After the loop: the first acc.len() entries are all of acc.                                R6
  Checkpoints.
  - Without the range of the entries: "precondition not satisfied" at the call of step.
  - Without p.wf(): "precondition not satisfied" at the call of step, and "postcondition not
    satisfied" on final(p).wf().
  - Without the p.state() invariant: "postcondition not satisfied" on the final(p).state() clause.
  - Without step 3: "invariant not satisfied at end of loop body" on the p.state() invariant.
  - Without step 4: "postcondition not satisfied" on the final(p).state() clause.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn simulate(p: &mut Particle, acc: &Vec<i32>)
    requires
        old(p).wf(),
        forall|k: int| 0 <= k < acc.len() ==> -A_MAX <= #[trigger] acc[k] <= A_MAX,
    ensures
        final(p).state() == run(old(p).state(), acc@),
        final(p).wf(),
// END SPEC
{
    for i in 0..acc.len()
        invariant
            forall|k: int| 0 <= k < acc.len() ==> -A_MAX <= #[trigger] acc[k] <= A_MAX,
            p.wf(),
            p.state() == run(old(p).state(), acc@.take(i as int)),
    {
        assert(acc@.take(i + 1).drop_last() =~= acc@.take(i as int));
        step(p, acc[i]);
    }
    assert(acc@.take(acc.len() as int) =~= acc@);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. step is a transcription of `next` into i32: W1 with a second quantity and two walls. The only
    proof lines are the two shift facts (R1). simulate is W2.
H2. step: assert that a >> 4 is a / 16 before adding it to p.v (R1), cut the sum, then assert the
    same about the cut velocity, held in a variable, before adding it to p.x. The bounds in wf
    then rule out every overflow (R2). In simulate the invariant is: the entries' range (R5), p.wf()
    (R4), and "p is where run puts it after the first i entries", that is, after acc@.take(i as int)
    (R6). `run` peels off the LAST entry, so take(i + 1).drop_last() must be seen to be take(i).
H3. step: assert((a >> 4) == a / 16) by (bit_vector); assert((v1 >> 4) == v1 / 16) by (bit_vector);
    simulate: invariant
            forall|k: int| 0 <= k < acc.len() ==> -A_MAX <= #[trigger] acc[k] <= A_MAX,
            p.wf(),
            p.state() == run(old(p).state(), acc@.take(i as int)),
        body: assert(acc@.take(i + 1).drop_last() =~= acc@.take(i as int));
        after the loop: assert(acc@.take(acc.len() as int) =~= acc@);
*/
