// E150 | Fixed timestep: how many physics steps this frame | 2-3 min | game loop accumulator, clamp, u64 / and % by a constant, wf() predicate on &mut self, Ghost<int> field update [R61]
// GOAL
//   A game draws frames at an uneven rate, but its physics must advance in equal steps of DT
//   nanoseconds (ns; DT is 1/60 s, rounded). The fixed-timestep loop (Glenn Fiedler, "Fix Your
//   Timestep!") keeps acc, the accumulator: real time that has passed but is not simulated yet.
//   Each frame it adds the frame's duration frame_ns to acc, runs as many whole steps as fit, and
//   keeps the rest for the next frame. Time is an integer number of ns, never a float.
//   A step costs time to compute. If a slow frame had to run very many steps, the next frame would
//   be slower still: the "spiral of death". The guard is a clamp: a frame counts as at most
//   MAX_FRAME ns (0.25 s), and the time beyond that is dropped.
//   Clock holds acc, steps (physics steps run so far) and the ghost (proof-only) int consumed, all
//   the time taken in so far, after clamping. wf() says that less than one step is waiting in acc,
//   and that steps * DT + acc is exactly consumed: no time is lost or invented.
//   Implement advance: take in one frame, update all three fields, and return n, the number of
//   physics steps this frame must run.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
const DT: u64 = 16_666_667;            // ns per physics step
const MAX_FRAME: u64 = 250_000_000;    // the most ns one frame may count for

struct Clock {
    acc: u64,               // ns not simulated yet
    steps: u64,             // physics steps run so far
    consumed: Ghost<int>,   // ns taken in so far, after clamping
}

// The part of a frame's duration that counts.
spec fn clamped(frame_ns: u64) -> int {
    if frame_ns <= MAX_FRAME { frame_ns as int } else { MAX_FRAME as int }
}

impl Clock {
    spec fn wf(&self) -> bool {
        &&& self.acc < DT
        &&& self.steps < 0x100_0000_0000    // 2^40
        &&& self.consumed@ == self.steps * DT + self.acc
    }
}
// END SPEC

impl Clock {
    /* SKELETON · advance
      1. Clamp the frame's duration to MAX_FRAME, in exec code: clamped is a spec fn, so the
         body cannot call it.                                                                R1
      2. The time to account for is self.acc plus the clamped duration. Name it: both the step
         count and the new acc come from it. It cannot overflow, since wf() bounds acc and the
         clamp bounds the rest.                                                           R1 R3
      3. Split that total into whole steps of DT, which is n, and a remainder, the new acc.  R2
      4. Add n to steps. The second requires leaves room below 2^40.                         R3
      5. Add the clamped duration to the ghost field consumed, in a proof block.             R4
      6. Return n. No assert is needed.
      Checkpoints. Without the clamp: "possible arithmetic underflow/overflow" on step 2's
      addition, and "postcondition not satisfied" on final(self).wf() and on the consumed
      clause. Each of these gives one error, "postcondition not satisfied" on final(self).wf()
      with ✘ on wf()'s last line: splitting only the clamped duration (the old acc forgotten);
      acc set to 0 instead of the remainder; acc not updated. Without step 4: the same, and also
      "postcondition not satisfied" on the steps clause. Without step 5: the same, and also
      "postcondition not satisfied" on the consumed clause.
      Try them on a copy of this file: `tools/check-file <copy>`.
    */
// BEGIN SPEC
    fn advance(&mut self, frame_ns: u64) -> (n: u64)
        requires
            old(self).wf(),
            old(self).steps + MAX_FRAME / DT + 1 < 0x100_0000_0000,
        ensures
            final(self).wf(),
            final(self).consumed@ == old(self).consumed@ + clamped(frame_ns),
            final(self).steps == old(self).steps + n,
            n <= MAX_FRAME / DT + 1,
// END SPEC
    {
        let frame = if frame_ns > MAX_FRAME { MAX_FRAME } else { frame_ns };
        let total = self.acc + frame;
        let n = total / DT;
        self.acc = total % DT;
        self.steps = self.steps + n;
        proof { self.consumed@ = self.consumed@ + frame; }
        n
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Forget the clamp first. How many whole steps of DT fit into the waiting time plus the new
    time, and what is left over? One operator answers each question (R2).
H2. Clamp frame_ns with an if (R1) and add self.acc. The quotient of the total by DT is n, and the
    remainder is the new acc (R2). Then steps grows by n (R3), and consumed grows by the clamped
    duration, not by frame_ns, in a proof block (R4).
H3. let total = self.acc + frame;   where frame is the clamped duration
    let n = total / DT;
    self.acc = total % DT;
*/
