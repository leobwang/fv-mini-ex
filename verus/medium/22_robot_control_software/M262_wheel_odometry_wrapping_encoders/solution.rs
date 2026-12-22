// M262 | Differential-drive odometry from wrapping encoders | 10-15 min | wrapping u16 counters, Ghost<Seq<int>> true counts, telescoping invariant, signed i64 accumulator bound
// GOAL
//   Wheel odometry of a two-wheeled (differential-drive) robot, after Odometry::update_from_pos in
//   the ros2_controllers diff_drive_controller. Subset modeled: ticks only, so no wheel radius, no
//   trigonometry and no timestamps. Added here: the ROS function takes wheel positions as doubles,
//   already unwrapped (normally by the encoder driver); this one reads the raw 16-bit counters and
//   does the unwrapping itself. Time is discrete: k counts control steps.
//   samples[k] = (left, right) are the wheels' 16-bit encoder counters at step k. A counter holds
//   the wheel's true count modulo 2^16 (0x1_0000) and may wrap many times during the run. The true
//   counts are the ghost sequences tl (left) and tr (right). Between two samples each wheel turns
//   by less than 2^15 (0x8000) ticks, in either direction (the half-range window).
//   travel(t) = t.last() - t[0] is a wheel's net count over the run: forward turns count up,
//   backward turns count down. Return the pair r with
//     r.0 = travel(tl) + travel(tr)   twice the net distance of the robot's center, in ticks
//                                     (forward positive; 100 forward then 100 back gives 0)
//     r.1 = travel(tr) - travel(tl)   the heading change times the wheel separation, in ticks
//                                     (positive = turned left)
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

fn tick_delta(prev: u16, cur: u16, Ghost(tp): Ghost<int>, Ghost(tc): Ghost<int>) -> (d: i64)
    requires
        prev == tp % 0x1_0000,
        cur == tc % 0x1_0000,
        -0x8000 < tc - tp < 0x8000,
    ensures
        d == tc - tp,
{
    let u = cur.wrapping_sub(prev);
    if u < 0x8000 { u as i64 } else { u as i64 - 0x1_0000 }
}

/* SKELETON · integrate
  1. Write a helper fn above the spec: two readings of ONE wheel (u16) and, as Ghost arguments,
     their true counts; it returns the signed step as an i64. Its requires are the counter model
     and the half-range window, its ensures "the step is the true difference".             R2, R3
  2. One running total per wheel, i64, start 0. Loop over the samples from the second one:
     for i in 1..samples.len(), so each pass has a previous sample.                            R4
  3. Invariants:
       samples.len() <= 0x1_0000         restated from `requires`                              R5
       encoder_trace(samples@, tl, tr)   restated from `requires`                              R6
       left == …                         the total so far, as "last true count seen minus the
                                         first"; the same for right with tr                    R4
       … <= left <= …                    two-sided, a literal times i; the same for right      R5
         (a step adds less than 0x8000 to either side, and 0x8000 * 0x1_0000 = 2^31 fits i64)
  4. In the body: read samples[i - 1] and samples[i] (this also makes the model known at both
     indices, R1), call the helper once per wheel with the matching true counts, and add.
  5. After the loop, return the sum and the difference of the totals. Nothing more to add.
  Checkpoints.
  - Helper without the window, or without subtracting 2^16 in the upper half: "postcondition not
    satisfied" in the helper. Helper without its ensures: "possible arithmetic underflow/overflow"
    on both additions in the loop.
  - Without the encoder_trace invariant, two errors; which two depends on the order of your lines.
    Each wheel's call and addition in one line: "possible arithmetic underflow/overflow" on the
    first addition and "precondition not satisfied" at its helper call. Both calls first (let dl = …;
    let dr = …;), then both additions: "precondition not satisfied" at both calls. Either way a note
    says "not all errors may have been reported": Verus lists only the first failures of a loop.
  - Without samples.len() <= 0x1_0000: "possible arithmetic underflow/overflow" on both additions.
    Without the two-sided bounds, or without just their lower halves: the same, and also on the final
    sum and difference.
  - Without the two "last minus first" invariants: "postcondition not satisfied" on both clauses.
  - With no loop, subtracting the first raw reading from the last: "postcondition not satisfied" on
    both clauses.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
// samples[k] = (left, right) counter readings at control step k; tl[k], tr[k] = the true counts.
spec fn encoder_trace(samples: Seq<(u16, u16)>, tl: Seq<int>, tr: Seq<int>) -> bool {
    &&& tl.len() == samples.len()
    &&& tr.len() == samples.len()
    &&& forall|k: int| 0 <= k < samples.len() ==> {
            &&& (#[trigger] samples[k]).0 == tl[k] % 0x1_0000
            &&& samples[k].1 == tr[k] % 0x1_0000
            &&& k >= 1 ==> -0x8000 < tl[k] - tl[k - 1] < 0x8000
            &&& k >= 1 ==> -0x8000 < tr[k] - tr[k - 1] < 0x8000
        }
}

// Net ticks turned by a wheel with true counts t, from the first sample to the last.
spec fn travel(t: Seq<int>) -> int {
    t.last() - t[0]
}

fn integrate(samples: &Vec<(u16, u16)>, Ghost(tl): Ghost<Seq<int>>, Ghost(tr): Ghost<Seq<int>>) -> (r: (i64, i64))
    requires
        1 <= samples.len() <= 0x1_0000,
        encoder_trace(samples@, tl, tr),
    ensures
        r.0 == travel(tl) + travel(tr),
        r.1 == travel(tr) - travel(tl),
// END SPEC
{
    let mut left: i64 = 0;
    let mut right: i64 = 0;
    for i in 1..samples.len()
        invariant
            samples.len() <= 0x1_0000,
            encoder_trace(samples@, tl, tr),
            left == tl[i - 1] - tl[0],
            right == tr[i - 1] - tr[0],
            -0x8000 * i <= left <= 0x8000 * i,
            -0x8000 * i <= right <= 0x8000 * i,
    {
        let prev = samples[i - 1];
        let cur = samples[i];
        left = left + tick_delta(prev.0, cur.0, Ghost(tl[i - 1]), Ghost(tl[i as int]));
        right = right + tick_delta(prev.1, cur.1, Ghost(tr[i - 1]), Ghost(tr[i as int]));
    }
    (left + right, right - left)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The first and the last reading are not enough: the counter may have wrapped in between. Add up
    one small signed step per sample instead, for each wheel (W1's loop, with R2's signed step).
H2. Put the signed step in a helper with ghost true counts (R2, R3). The invariant says each total
    is the true count at the last sample seen minus the first one (R4), bounded on both sides by a
    literal times i (R5), with the model and the length bound restated (R5, R6).
H3. Helper: let u = cur.wrapping_sub(prev); u as i64, minus 0x1_0000 when u >= 0x8000.
    invariant left == tl[i - 1] - tl[0], -0x8000 * i <= left <= 0x8000 * i (the same for right, tr),
    body: left = left + tick_delta(samples[i - 1].0, samples[i].0, Ghost(tl[i - 1]), Ghost(tl[i as int]));
*/
