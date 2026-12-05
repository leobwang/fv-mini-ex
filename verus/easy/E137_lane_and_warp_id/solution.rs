// E137 | Lane and warp id by bit operations | 2-3 min | by (bit_vector), >> and & bridged to / and %, tuple result, warp = 32 lanes
// GOAL
//   A GPU runs the threads of a 1D block in warps of 32. Thread tid (threadIdx.x, a u32) sits in
//   warp tid >> 5 (shift right by 5: drop the low 5 bits) at lane tid & 31 (keep the low 5 bits).
//   Return the pair (warp, lane) computed that way, and prove what it means: lane < 32 and
//   tid == warp * 32 + lane.
//
// GUIDE
//   Entries R1–R2 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lane_warp
  1. Compute the pair as the kernel does, (tid >> 5, tid & 31), and return it.
  2. The ordinary solver knows nothing about >> and &, but it does know / and % by a literal.
     Bridge the shift to division: one bit-vector assert that tid >> 5 is tid / 32.            R1
  3. Bridge the mask to remainder the same way: tid & 31 is tid % 32.                         R2
  4. Nothing more: from the two bridges, lane < 32 and tid == warp * 32 + lane are plain
     linear facts about / and % by 32, which the ordinary solver proves (as in W1).
  Checkpoints. Without step 2: "postcondition not satisfied" on tid == warp * 32 + lane.
  Without step 3: "postcondition not satisfied" on lane < 32 and on tid == warp * 32 + lane.
*/
// BEGIN SPEC
// MODELS: NVIDIA blog 'Using CUDA Warp-Level Primitives': int laneId = threadIdx.x & 0x1f;
// with the warp id as the remaining high bits, threadIdx.x >> 5 (1D block, warpSize 32).
fn lane_warp(tid: u32) -> (r: (u32, u32))
    ensures
        r.0 == tid >> 5,
        r.1 == tid & 31,
        r.1 < 32,
        tid as int == r.0 as int * 32 + r.1 as int,
// END SPEC
{
    // WHY: >> and & mean nothing to the ordinary solver; bridged to / and % by 32, they are linear.
    assert(tid >> 5 == tid / 32) by (bit_vector);
    assert(tid & 31 == tid % 32) by (bit_vector);
    (tid >> 5, tid & 31)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The first two ensures clauses say what to return. The other two need facts about >> and &,
    which only the bit-vector solver has (R1, R2).
H2. Turn the bit operations into arithmetic the ordinary solver understands: tid >> 5 == tid / 32
    (R1) and tid & 31 == tid % 32 (R2), each by (bit_vector). The rest follows, as in W1.
H3. assert(tid >> 5 == tid / 32) by (bit_vector);
    assert(tid & 31 == tid % 32) by (bit_vector);
    (tid >> 5, tid & 31)
*/
