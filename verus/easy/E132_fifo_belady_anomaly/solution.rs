// E132 | FIFO's Belady anomaly | 1-2 min | by (compute_only), Seq-state simulation, recursive membership
// GOAL
//   FIFO page replacement with cap frames: frames is the Seq of resident pages, oldest at index 0.
//   An access to page x is a hit when mem(frames, x) (x is resident) and changes nothing; otherwise
//   it is a fault, which loads x at the end, first evicting the oldest page frames[0] when all cap
//   frames are full (fifo_step). fifo_faults(t, cap, frames) counts the faults of the trace t from
//   the state frames. Prove that on belady_trace() = 1 2 3 4 1 2 5 1 2 3 4 5, starting empty,
//   3 frames give 9 faults and 4 frames give 10: more memory, more faults (Belady's anomaly).
//   LRU never does this: see the hard problem "LRU has no Belady anomaly".
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · fifo_belady_anomaly
  1. The first clause, the 3-frame count, is a closed term: no variables, only spec fns, a Seq
     literal and numbers. One assert of exactly that clause, evaluated by the interpreter alone,
     runs the whole simulation; a plain assert would unfold fifo_faults one level only.        R1
  2. The second clause, the 4-frame count: the same, one line.                                  R1
  3. Nothing else: the ensures follow from the two asserted facts. The frozen mem is a
     recursion rather than Seq::contains, so the interpreter can evaluate it.                   R2
  Checkpoints. Without step 1: "postcondition not satisfied" on
  fifo_faults(belady_trace(), 3, seq![]) == 9. Without step 2: the same on the 4-frame clause.
  With an empty body: both.
*/
// BEGIN SPEC
spec fn mem(s: Seq<nat>, x: nat) -> bool
    decreases s.len(),
{
    if s.len() == 0 { false } else { s[0] == x || mem(s.drop_first(), x) }
}

spec fn fifo_step(frames: Seq<nat>, cap: nat, x: nat) -> Seq<nat> {
    if mem(frames, x) {
        frames
    } else if frames.len() < cap {
        frames.push(x)
    } else {
        frames.drop_first().push(x)
    }
}

spec fn fifo_faults(t: Seq<nat>, cap: nat, frames: Seq<nat>) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        (if mem(frames, t[0]) { 0nat } else { 1nat }) + fifo_faults(t.drop_first(), cap, fifo_step(frames, cap, t[0]))
    }
}

spec fn belady_trace() -> Seq<nat> {
    seq![1, 2, 3, 4, 1, 2, 5, 1, 2, 3, 4, 5]
}

proof fn fifo_belady_anomaly()
    ensures
        fifo_faults(belady_trace(), 3, seq![]) == 9,
        fifo_faults(belady_trace(), 4, seq![]) == 10,
// END SPEC
{
    assert(fifo_faults(belady_trace(), 3, seq![]) == 9) by (compute_only);
    assert(fifo_faults(belady_trace(), 4, seq![]) == 10) by (compute_only);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each clause is a closed term (no variables), so Verus's interpreter can run the whole
    simulation, carrying the frames from one access to the next (R1).
H2. Assert each clause itself, evaluated by computation alone. The frozen mem is a recursion, so
    the interpreter decides every hit/miss test (R2); a plain assert gets one unfolding.
H3. assert(fifo_faults(belady_trace(), 3, seq![]) == 9) by (compute_only); then the same form for
    4 frames and 10.
*/
