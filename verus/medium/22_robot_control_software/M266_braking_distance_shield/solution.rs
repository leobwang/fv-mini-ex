// M266 | Braking-distance shield for a static obstacle | 20 min | recursive spec fn, "done + rest" loop invariant, bound by progress, induction lemma, untrusted input, closed-loop invariant over a Seq [R68]
// GOAL
//   Runtime assurance (the simplex architecture): an untrusted planner proposes accelerations, and
//   a small verified shield in front of the motors lets a proposal through only if the cart can
//   still brake in time afterwards. In ROS 2, Nav2's collision_monitor plays this role: its
//   "approach" mode simulates the robot forward to find a collision. Subset modeled: a cart on a
//   straight track, one static obstacle, exact integer state; no sensing error, no delay.
//   Time is discrete (ticks). The state is a position x (mm, growing toward the obstacle at OBS)
//   and a speed v (mm per tick, never negative). In one tick under acceleration a the speed becomes
//   v + a, clamped to 0 .. VMAX, and then the cart moves by the NEW speed (semi-implicit Euler).
//   Full braking is a = -AMAX. stop_dist(v) is the distance still covered when braking from v:
//   from v = 10 the speeds are 7, 4, 1, 0, so it is 12. A state is brake-safe if
//   0 <= v <= VMAX and x + stop_dist(v) <= OBS: full braking stops at or before the obstacle.
//   (1) From a brake-safe state, shield returns the proposal a_prop if it is in range
//       (-AMAX .. AMAX) and the state after it is brake-safe, and -AMAX otherwise. Either way the
//       next state is brake-safe again. a_prop may be any i64; nothing is assumed about it.
//       Example: at x = 499_985, v = 10 the proposal -2 passes (x = 499_993, v = 8, and
//       stop_dist(8) = 5 + 2 = 7 ends exactly at 500_000), but -1 is replaced by -3
//       (499_994 + 6 + 3 = 500_003).
//   (2) never_passes: from a brake-safe start, whatever the planner proposes, the shielded cart
//       stays brake-safe and never passes the obstacle.
//
// GUIDE
//   Entries R1–R7 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below with a hole has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

proof fn stop_dist_nonneg(v: int)
    ensures
        stop_dist(v) >= 0,
    decreases v,
{
    if v > 0 {
        stop_dist_nonneg(next_v(v, -AMAX));
    }
}

// The braking run from speed v0, simulated tick by tick; w is the simulated speed.
fn brake_dist(v0: i64) -> (d: i64)
    requires
        0 <= v0 <= VMAX,
    ensures
        d == stop_dist(v0 as int),
        0 <= d <= 1_000_000,
{
    let mut w = v0;
    let mut d: i64 = 0;
    while w > 0
        invariant
            0 <= w <= v0 <= VMAX,
            d + stop_dist(w as int) == stop_dist(v0 as int),
            0 <= d <= 1000 * (v0 - w),
        decreases w,
    {
        w = if w > AMAX { w - AMAX } else { 0 };
        d = d + w;
    }
    d
}

/* SKELETON · shield
  Write two helpers above this comment, then the body. The constants VMAX, AMAX and OBS can be used
  in exec and in spec code.
  1. An exec fn that simulates full braking from a speed v0 (0 <= v0 <= VMAX) and returns
     stop_dist(v0) as an i64. Keep a simulated speed w (start v0) and a distance d (start 0). While
     w > 0, one pass is one tick of the plant: which speed does it move by?               R2, W1
     Its ensures: the exact value, and a range, because the caller will add the result to x.
     Invariants:
       … <= w <= … <= VMAX           w only comes down from v0, and v0 is in range           R3
       d + … == …                    what is covered so far plus what is still to come       R2
       0 <= d <= …                   a bound by progress: a pass adds at most VMAX and        R3
                                     lowers w by at least 1
     and a decreases clause. One pass is one unfolding of stop_dist, which Verus does itself (R1).
  2. A proof fn by induction: stop_dist(v) is never negative.                                R4
  3. Body: a_prop comes from an untrusted planner. Deal with a proposal outside -AMAX .. AMAX
     before computing with it.                                                               R6
  4. Compute the speed after the proposal, clamped to 0 .. VMAX as next_v does.
  5. Test whether the state after the proposal is brake-safe, with step 1's fn. The additions with
     x need an upper bound on x, and `requires` bounds only a sum that contains x.            R5
  6. Return the proposal or -AMAX. Nothing to prove in either case: that braking keeps a brake-safe
     state brake-safe is one unfolding of stop_dist(v), and Verus does it itself.
  Checkpoints, in step 1's fn.
  - No invariants: "postcondition not satisfied" on both ensures and "possible arithmetic
    underflow/overflow" on the addition. No "covered + still to come" invariant: "postcondition not
    satisfied" on the exact value only. No bound on d: the overflow error on the addition, and
    "postcondition not satisfied" on the range.
  - `<= VMAX` left out of the invariant on w: "invariant not satisfied at end of loop body" on the
    "covered + still to come" invariant, and the overflow error on the addition.
  - Adding the speed from before the braking tick: "invariant not satisfied at end of loop body" on
    the "covered + still to come" invariant.
  Checkpoints, in shield.
  - No range in the helper's ensures: "possible arithmetic underflow/overflow" on the addition of
    its result, with a ✘ for each end of i64.
  - No bound on x: "possible arithmetic underflow/overflow" on every addition that involves x, for
    x + w with ✘ on `x + w < 9223372036854775808` (2^63; w: your name for the new speed).
  - The range test placed after v + a_prop: "possible arithmetic underflow/overflow" on v + a_prop.
    No range test at all: the same, and "postcondition not satisfied" on a == filtered(…).
  - Testing only the next position (new x <= OBS), or only the current state (x plus the stopping
    distance from v): "postcondition not satisfied" on both ensures. Always braking: on
    a == filtered(…) only.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
const VMAX: i64 = 1000;  // top speed, mm per tick
const AMAX: i64 = 3;  // largest acceleration and braking, mm per tick per tick
const OBS: i64 = 500_000;  // position of the obstacle, mm

// The speed after one tick under acceleration a.
spec fn next_v(v: int, a: int) -> int {
    if v + a < 0 { 0 } else if v + a > VMAX { VMAX as int } else { v + a }
}

// The plant: a state is (position, speed). The speed changes first, then the cart moves by it.
spec fn tick(s: (int, int), a: int) -> (int, int) {
    (s.0 + next_v(s.1, a), next_v(s.1, a))
}

// The distance still covered when braking fully, tick after tick, from speed v.
spec fn stop_dist(v: int) -> int
    decreases v,
{
    if v <= 0 { 0 } else { next_v(v, -AMAX) + stop_dist(next_v(v, -AMAX)) }
}

// Full braking from s stops at or before the obstacle.
spec fn brake_safe(s: (int, int)) -> bool {
    0 <= s.1 <= VMAX && s.0 + stop_dist(s.1) <= OBS
}

// What the shield lets through: the proposal a if it is in range and keeps the cart brake-safe,
// full braking otherwise.
spec fn filtered(s: (int, int), a: int) -> int {
    if -AMAX <= a <= AMAX && brake_safe(tick(s, a)) { a } else { -AMAX }
}

fn shield(x: i64, v: i64, a_prop: i64) -> (a: i64)
    requires
        brake_safe((x as int, v as int)),
    ensures
        a == filtered((x as int, v as int), a_prop as int),
        brake_safe(tick((x as int, v as int), a as int)),
// END SPEC
{
    if a_prop < -AMAX || a_prop > AMAX {
        return -AMAX;
    }
    let u = v + a_prop;
    let w = if u < 0 { 0 } else if u > VMAX { VMAX } else { u };
    // WHY: `requires` bounds x + stop_dist(v), not x itself.
    proof { stop_dist_nonneg(v as int); }
    if x + w + brake_dist(w) <= OBS { a_prop } else { -AMAX }
}

/* SKELETON · never_passes
  1. Induction on the number of proposals: for nonempty props, get the claim for the run without its
     last proposal.                                                                          R7
     The last tick needs no step: a proposal that passed was tested, and a braking tick keeps the
     state brake-safe (one unfolding, as in shield).
  2. Outside the `if`: brake-safe bounds a sum that contains the position, and the second ensures is
     about the position alone.                                                           R4, R5
  Checkpoints. No induction step: "postcondition not satisfied" on both ensures. The self-call
  without the `if`: "could not prove termination". Without step 2: "postcondition not satisfied" on
  run(s, props).0 <= OBS only.
*/
// BEGIN SPEC
// The closed loop: the state after the proposals props, each one passed through the shield.
spec fn run(s: (int, int), props: Seq<int>) -> (int, int)
    decreases props.len(),
{
    if props.len() == 0 {
        s
    } else {
        let p = run(s, props.drop_last());
        tick(p, filtered(p, props.last()))
    }
}

proof fn never_passes(s: (int, int), props: Seq<int>)
    requires
        brake_safe(s),
    ensures
        brake_safe(run(s, props)),
        run(s, props).0 <= OBS,
    decreases props.len(),
// END SPEC
{
    if props.len() > 0 {
        never_passes(s, props.drop_last());
    }
    stop_dist_nonneg(run(s, props).1);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The shield must know where the cart would stop, and only a simulation of the braking run tells
    it: write that loop as its own fn (R2, W1's shape). The last ensures of never_passes needs a
    small lemma (R4). The same lemma is one way to bound x in shield (R5).
H2. Loop: speed w from v0 down by AMAX, stopping at 0; add the reduced speed to d. Invariant: d plus
    stop_dist of the current w is stop_dist(v0) (R2), and d is at most VMAX times the speed already
    lost (R3). Shield: range test with an early return (R6), clamp, lemma at the current v (R5), one
    comparison. never_passes: self-call on props.drop_last() (R7), then the lemma at the final speed.
H3. fn brake_dist(v0: i64) -> (d: i64) requires 0 <= v0 <= VMAX,
      ensures d == stop_dist(v0 as int), 0 <= d <= 1_000_000,
      invariant 0 <= w <= v0 <= VMAX, d + stop_dist(w as int) == stop_dist(v0 as int),
        0 <= d <= 1000 * (v0 - w), decreases w,
    proof fn stop_dist_nonneg(v: int) ensures stop_dist(v) >= 0, decreases v,
      calls itself at next_v(v, -AMAX) when v > 0.
    shield, before the additions: proof { stop_dist_nonneg(v as int); }
    never_passes, last line: stop_dist_nonneg(run(s, props).1);
*/
