// H130 | Warp inclusive scan by shuffle-up | 30-60 min | warp shuffle-up scan (CUDA, CUB), window-sum invariant with a clamped start, induction on a doubling offset (decreases 64 - d), generalizing the start vector, range-split lemma, assert forall with a case split, Seq::new, milestones
// GOAL
//   Model: the CUDA warp inclusive scan by __shfl_up_sync (CUDA Programming Guide shuffle
//   example, CUB WarpScanShfl) for one warp of 32 lanes: full mask 0xffffffff, width 32, int
//   values, lockstep rounds (every lane reads the values from before the round). v is the lane
//   vector, v.len() == 32, and lane l (0 <= l < 32) holds v[l].
//   shfl_up(v, d)[l] is what lane l receives from __shfl_up_sync(0xffffffff, x, d): v[l - d] when
//   the source lane l - d is in [0, 32), else its own v[l]. One round with offset d is
//   round(v, d)[l] = v[l] + shfl_up(v, d)[l] when l >= d, else v[l] (`if (lane >= d) x += y;`).
//   scan_from(v, d) runs the rounds d, 2d, 4d, ... while the offset is in (0, 32), and
//   scan(v) = scan_from(v, 1) is the whole loop: offsets 1, 2, 4, 8, 16.
//   wsum(v, lo, hi) = v[lo] + ... + v[hi - 1], and 0 when lo >= hi.
//   Prove warp_scan: after the loop every lane l holds its inclusive prefix sum
//   v[0] + ... + v[l] = wsum(v, 0, l + 1).
//   Banned: reveal_with_fuel, compute, compute_only. With enough fuel, or by evaluating each
//   lane with `by (compute_only)`, the verifier unrolls all five rounds and all 32 sums by brute
//   force; the exercise is the invariant that makes the proof work round by round.
// BANNED: reveal_with_fuel, compute, compute_only
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn below has a SKELETON: the order in which those entries are used. The work is
//   in the five milestones at the end of the file.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// MODELS: CUDA Programming Guide, warp shuffle functions: int y = __shfl_up_sync(0xffffffff, x, d);
pub open spec fn shfl_up(v: Seq<int>, d: int) -> Seq<int> {
    Seq::new(32, |l: int| if 0 <= l - d < 32 { v[l - d] } else { v[l] })
}

// MODELS: CUB WarpScanShfl::InclusiveScanStep (cub/warp/specializations/warp_scan_shfl.cuh): if (lane >= d) x += y;
pub open spec fn round(v: Seq<int>, d: int) -> Seq<int> {
    Seq::new(32, |l: int| if l >= d { v[l] + shfl_up(v, d)[l] } else { v[l] })
}

// MODELS: CUDA warp inclusive scan: for (int d = 1; d < 32; d <<= 1) { ... }
pub open spec fn scan_from(v: Seq<int>, d: int) -> Seq<int>
    decreases 64 - d,
{
    if 0 < d < 32 { scan_from(round(v, d), 2 * d) } else { v }
}

// MODELS: CUB WarpScan::InclusiveSum(input, inclusive_output): the whole shuffle loop
pub open spec fn scan(v: Seq<int>) -> Seq<int> {
    scan_from(v, 1)
}

// MODELS: CUB WarpScan::InclusiveSum: inclusive_output of lane l = input[0] + ... + input[l]
pub open spec fn wsum(v: Seq<int>, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if lo >= hi { 0 } else { wsum(v, lo, hi - 1) + v[hi - 1] }
}
// END SPEC

/* SKELETON · warp_scan
  scan(v) is scan_from(v, 1), and scan_from unfolds one round at a time: scan_from(w, d) is
  scan_from(round(w, d), 2 * d) while 0 < d < 32. So an induction over the rounds cannot be
  about v alone: after one round the vector is round(v, 1), not v. State it for ANY lane vector
  w at ANY offset d that satisfies an invariant relating w to v (W2). The work is in the five
  milestones after this proof fn.
  1. has_width(v, w, d), the invariant (its body is a hole). Its role: w has 32 lanes, and lane
     l holds the sum of the d inputs that end at lane l, v[first(l, d)] + ... + v[l], where
     first(l, d), given, cuts the window off at lane 0. Before any round (d = 1) the window is
     v[l] alone; once d >= 32 every window starts at lane 0, which is warp_scan's ensures.
  2. lemma_wsum_concat: a sum range splits at any mid point. Induction on the right part,
     peeling off the last element as wsum does; add a `decreases` line.                      R1
  3. lemma_width_one: v itself has width 1. Prove the forall lane by lane. For a lane,
     wsum(v, l, l + 1) unfolds one level by itself; the inner sum on the empty range needs
     one more.                                                                             R3 R2
  4. lemma_round_window: one round doubles the width. Lane by lane, split on whether the lane
     adds (l >= d). If it does, it adds the two windows ending at l and at l - d; they sit next
     to each other, and together they are the width-2d window ending at l: lemma_wsum_concat,
     at the right three points, says so. If it does not, both windows already start at lane 0
     and nothing is needed. The lemma's requires is guaranteed only in the first branch. R3 R4 W1
  5. lemma_scan_from: induction on d with scan_from's own measure, so the measure stays >= 0 at
     the call (R5). While d < 32: step 4, then the call at 2d. Once d >= 32 the width-d
     windows already start at lane 0, and the verifier sees that by itself.                R5 W2
  6. warp_scan: step 3, then step 5 at w = v, d = 1.                                         W2
  Checkpoints (try them on a copy: `tools/check-file <copy>` verifies it as it stands).
  lemma_wsum_concat without the recursive call: "postcondition not satisfied" on its ensures.
  lemma_width_one without the extra unfolding: "assertion failed" on the assert forall.
  lemma_round_window without the lemma_wsum_concat call: "assertion failed" on the assert
  forall; calling it outside the l >= d branch: "precondition not satisfied" on its
  lo <= mid <= hi. lemma_scan_from without step 4: "precondition not satisfied" at the
  recursive call; without the recursive call: "postcondition not satisfied"; with
  `decreases 32 - d`: "could not prove termination" at the recursive call. warp_scan without
  step 3: "precondition not satisfied" at the lemma_scan_from call; without that call:
  "postcondition not satisfied" on both ensures.
*/
// BEGIN SPEC
proof fn warp_scan(v: Seq<int>)
    requires
        v.len() == 32,
    ensures
        scan(v).len() == 32,
        forall|l: int| 0 <= l < 32 ==> #[trigger] scan(v)[l] == wsum(v, 0, l + 1),
// END SPEC
{
    lemma_width_one(v);
    lemma_scan_from(v, v, 1);
}

/// The first lane of the width-d window that ends at lane l: l - d + 1, cut off at lane 0.
pub open spec fn first(l: int, d: int) -> int {
    if l - d + 1 > 0 { l - d + 1 } else { 0 }
}

// MILESTONE (optional: change or delete)
/// w has 32 lanes, and every lane l holds v[first(l, d)] + ... + v[l].
pub open spec fn has_width(v: Seq<int>, w: Seq<int>, d: int) -> bool {
    w.len() == 32 && forall|l: int| 0 <= l < 32 ==> #[trigger] w[l] == wsum(v, first(l, d), l + 1)
}

// MILESTONE (optional: change or delete)
proof fn lemma_wsum_concat(v: Seq<int>, lo: int, mid: int, hi: int)
    requires
        lo <= mid <= hi,
    ensures
        wsum(v, lo, hi) == wsum(v, lo, mid) + wsum(v, mid, hi),
    decreases hi - mid,
{
    if mid < hi {
        lemma_wsum_concat(v, lo, mid, hi - 1);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_width_one(v: Seq<int>)
    requires
        v.len() == 32,
    ensures
        has_width(v, v, 1),
{
    assert forall|l: int| 0 <= l < 32 implies #[trigger] v[l] == wsum(v, first(l, 1), l + 1) by {
        // WHY: wsum(v, l, l + 1) unfolds one level; the inner wsum(v, l, l) stays folded.
        assert(wsum(v, l, l) == 0);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_round_window(v: Seq<int>, w: Seq<int>, d: int)
    requires
        d >= 1,
        has_width(v, w, d),
    ensures
        has_width(v, round(w, d), 2 * d),
{
    assert forall|l: int| 0 <= l < 32 implies #[trigger] round(w, d)[l] == wsum(v, first(l, 2 * d), l + 1) by {
        if l >= d {
            // WHY: w[l - d] covers [first(l, 2 * d), l - d + 1) and w[l] covers [l - d + 1, l + 1).
            lemma_wsum_concat(v, first(l, 2 * d), l - d + 1, l + 1);
        }
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_scan_from(v: Seq<int>, w: Seq<int>, d: int)
    requires
        d >= 1,
        has_width(v, w, d),
    ensures
        has_width(v, scan_from(w, d), 32),
    decreases 64 - d,  // WHY: 32 - d is negative at the call 2 * d when d > 16
{
    if d < 32 {
        lemma_round_window(v, w, d);
        lemma_scan_from(v, round(w, d), 2 * d);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Generalize as in W2: a lemma about scan_from(w, d) for every w that already has the right
    shape at offset d. The shape after the rounds below d: lane l holds the last d inputs
    ending at l, cut off at lane 0. Each round doubles d (R5), and the round's per-lane case
    split is W1's pattern on two adjacent windows.
H2. has_width(v, w, d): w.len() == 32 and, for every lane l, w[l] == wsum(v, first(l, d), l + 1)
    (put #[trigger] on w[l]). One round: for l >= d the lane adds w[l - d], whose window
    [first(l, 2d), l - d + 1) ends where w[l]'s window [l - d + 1, l + 1) starts, so
    lemma_wsum_concat at those three points glues them. lemma_wsum_concat: decreases hi - mid,
    recursive call with hi - 1. lemma_width_one: assert wsum(v, l, l) == 0 inside an assert
    forall. lemma_scan_from: decreases 64 - d.
H3. has_width body:
        w.len() == 32 && forall|l: int| 0 <= l < 32 ==> #[trigger] w[l] == wsum(v, first(l, d), l + 1)
    lemma_wsum_concat: decreases hi - mid,  then  if mid < hi { lemma_wsum_concat(v, lo, mid, hi - 1); }
    lemma_width_one:
        assert forall|l: int| 0 <= l < 32 implies #[trigger] v[l] == wsum(v, first(l, 1), l + 1) by {
            assert(wsum(v, l, l) == 0);
        }
    lemma_round_window:
        assert forall|l: int| 0 <= l < 32 implies #[trigger] round(w, d)[l] == wsum(v, first(l, 2 * d), l + 1) by {
            if l >= d { lemma_wsum_concat(v, first(l, 2 * d), l - d + 1, l + 1); }
        }
    lemma_scan_from: decreases 64 - d,
        then  if d < 32 { lemma_round_window(v, w, d); lemma_scan_from(v, round(w, d), 2 * d); }
    warp_scan: lemma_width_one(v); lemma_scan_from(v, v, 1);
*/
