// M265 | Joint position, velocity and acceleration limiter | 15-20 min | interval intersection, per-entry loop invariant, exists witness, all-or-nothing Option<Vec>
// GOAL
//   The last filter before the motors of a robot arm, after the joint limiter of ros2_control
//   (package joint_limits, JointSaturationLimiter). Subset modeled: position commands with limits on
//   position, velocity and acceleration; no jerk, effort or soft limits; integers, not doubles.
//   Also left out: ROS can have a separate limit for slowing down, and it brakes all joints when one
//   is too close to its position limit to stop in time. This filter has one acceleration limit and
//   looks one tick ahead, so it can let a joint run up to a limit where ROS would brake earlier.
//   Changed here: when the limits of a joint conflict, the ROS limiter still writes a command; this
//   one refuses the whole command, and the caller must stop the robot.
//   Time is discrete, one control period is one tick. For joint i, with lengths in position units:
//     target[i]            the requested next position: any i32, not trusted
//     pos[i], vel[i]       the measured position, and the velocity in units per tick
//     lims[i]              lo..hi the position range, vmax the largest speed, amax the largest
//                          change of velocity in one tick
//   Moving to q in one tick gives velocity q - pos[i], so q is allowed when it lies in all three of
//     [lo, hi],   [pos - vmax, pos + vmax],   [pos + vel - amax, pos + vel + amax].
//   Their intersection is [feas_lo, feas_hi], empty when feas_lo > feas_hi. That happens when a joint
//   moves toward a position limit too fast to slow down in one tick (stuck).
//   Return None when some joint is stuck. Otherwise return Some(out), where out[i] is target[i]
//   clamped into joint i's interval. Never return a command for only some of the joints.
//   Example: pos 95, vel 10, lo 0, hi 100, vmax 20. With amax 8 the interval is [97, 100], so target
//   200 becomes 100 and target 0 becomes 97. With amax 2 it is [103, 100]: stuck.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · limit
  1. Start with an empty result Vec and loop over the joints: for i in 0..lims.len().          R4
  2. Invariants, first what the loop would forget:
       the four lengths are equal                        restated from `requires`              R3
       joint_ok for every joint                          restated from `requires`              R3
     then what it has built:
       the length of the result                                                                R4
       every entry pushed so far is the clamped target   (the last postcondition, with the
                                                         bound lims.len() replaced by i)       R4
     One more invariant is needed and is not listed. Look at the return after the loop: which of
     its goals says something about all joints, and do the invariants above imply it?          R6
  3. In the body, read lims[i] before you add anything: that makes joint_ok known at i, and with
     it every sum of the spec's formulas fits in i32.                                          R1
  4. Compute the two ends of the interval, each the largest or smallest of three numbers.      R2
  5. An empty interval ends the function with None. Name the witness just before the return.   R5
  6. Otherwise clamp the target and push it. The max/min methods or an `if` chain both work,
     and nothing needs proving.                                                                R2
  Checkpoints.
  - Without the joint_ok invariant: "possible arithmetic underflow/overflow" on the first two sums
    of the body, whichever they are. The same on pos[i] + vel[i] alone when lims[i] is read later.
  - Without the equal lengths: "precondition not satisfied" at the first two reads of the other Vecs.
  - Without the length of the result: "invariant not satisfied at end of loop body" on the entries,
    and "postcondition not satisfied" on out.len() == lims.len().
  - Without the invariant that is not listed: "postcondition not satisfied" on `r is None <==> …`,
    marked `at the end of the function body`, under Some(out).
  - Without naming the witness: the same clause, but marked `at this exit`, under return None.
  - With the test lo >= hi: "assertion failed" on the witness. An interval with one point is fine.
  - Without vmax in the two ends: "invariant not satisfied at end of loop body" on the entries only.
    (vmax alone never makes the interval empty: pos and vel already respect the limits, by joint_ok.)
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
// One joint's limits: position range [lo, hi], largest speed vmax, largest speed change amax.
#[derive(Clone, Copy)]
struct Lim { lo: i32, hi: i32, vmax: i32, amax: i32 }

spec fn max3(a: int, b: int, c: int) -> int {
    if a >= b && a >= c { a } else if b >= c { b } else { c }
}

spec fn min3(a: int, b: int, c: int) -> int {
    if a <= b && a <= c { a } else if b <= c { b } else { c }
}

// Lowest and highest next position allowed for a joint at position p with velocity v.
spec fn feas_lo(p: int, v: int, l: Lim) -> int {
    max3(l.lo as int, p - l.vmax, p + v - l.amax)
}

spec fn feas_hi(p: int, v: int, l: Lim) -> int {
    min3(l.hi as int, p + l.vmax, p + v + l.amax)
}

spec fn clamp(x: int, a: int, b: int) -> int {
    if x < a { a } else if x > b { b } else { x }
}

// The measured state respects the limits, and every magnitude is at most 2^28.
spec fn joint_ok(p: int, v: int, l: Lim) -> bool {
    &&& -0x1000_0000 <= l.lo <= p <= l.hi <= 0x1000_0000
    &&& 0 <= l.vmax <= 0x1000_0000
    &&& 0 <= l.amax <= 0x1000_0000
    &&& -l.vmax <= v <= l.vmax
}

// Joint i has no allowed next position.
spec fn stuck(pos: Seq<i32>, vel: Seq<i32>, lims: Seq<Lim>, i: int) -> bool {
    feas_lo(pos[i] as int, vel[i] as int, lims[i]) > feas_hi(pos[i] as int, vel[i] as int, lims[i])
}

fn limit(target: &Vec<i32>, pos: &Vec<i32>, vel: &Vec<i32>, lims: &Vec<Lim>) -> (r: Option<Vec<i32>>)
    requires
        target.len() == pos.len() == vel.len() == lims.len(),
        forall|i: int| 0 <= i < lims.len() ==> joint_ok(pos[i] as int, vel[i] as int, #[trigger] lims[i]),
    ensures
        r is None <==> exists|i: int| 0 <= i < lims.len() && #[trigger] stuck(pos@, vel@, lims@, i),
        r matches Some(out) ==> out.len() == lims.len(),
        r matches Some(out) ==> forall|i: int| 0 <= i < lims.len() ==> #[trigger] out[i] == clamp(
            target[i] as int,
            feas_lo(pos[i] as int, vel[i] as int, lims[i]),
            feas_hi(pos[i] as int, vel[i] as int, lims[i]),
        ),
// END SPEC
{
    let mut out: Vec<i32> = Vec::new();
    for i in 0..lims.len()
        invariant
            target.len() == pos.len() == vel.len() == lims.len(),
            forall|k: int| 0 <= k < lims.len() ==> joint_ok(pos[k] as int, vel[k] as int, #[trigger] lims[k]),
            out.len() == i,
            forall|k: int| 0 <= k < i ==> !stuck(pos@, vel@, lims@, k),
            forall|k: int| 0 <= k < i ==> #[trigger] out[k] == clamp(
                target[k] as int,
                feas_lo(pos[k] as int, vel[k] as int, lims[k]),
                feas_hi(pos[k] as int, vel[k] as int, lims[k]),
            ),
    {
        let l = lims[i];
        let p = pos[i];
        let v = vel[i];
        let lo = l.lo.max(p - l.vmax).max(p + v - l.amax);
        let hi = l.hi.min(p + l.vmax).min(p + v + l.amax);
        if lo > hi {
            assert(stuck(pos@, vel@, lims@, i as int));
            return None;
        }
        out.push(target[i].max(lo).min(hi));
    }
    Some(out)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. This is W1's loop (one computed entry per joint, with the model restated) plus W2's early exit.
    The difference is the contract: W2 promises something only when it stops early, here `is None`
    has a <==> (R6), so Some also makes a claim about every joint.
H2. Invariants: lengths and joint_ok restated (R3); out.len() == i and every pushed entry right (R4);
    and that no joint passed so far is stuck, which the final Some needs (R6). Before `return None`,
    assert that joint i is stuck (R5).
H3. The missing invariant: forall|k: int| 0 <= k < i ==> !stuck(pos@, vel@, lims@, k).
    The lower end, with l = lims[i], p = pos[i], v = vel[i]: l.lo.max(p - l.vmax).max(p + v - l.amax);
    the upper end is the same with min, hi and +. The witness: assert(stuck(pos@, vel@, lims@, i as int));
*/
