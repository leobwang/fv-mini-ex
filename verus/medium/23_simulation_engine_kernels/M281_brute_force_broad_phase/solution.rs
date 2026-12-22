// M281 | All overlapping pairs, brute force | 15-20 min | nested loops, exact result set (<==> over Seq::contains), Seq of tuples, no_duplicates, invariant over the part scanned so far, broadcast use, AABB, collision detection
// GOAL
//   The "broad phase" of a physics engine: before any exact and slow contact test, list the pairs of
//   objects whose bounding boxes overlap. An AABB (axis-aligned bounding box) is a rectangle with
//   sides parallel to the x and y axes, given by its corners (min_x, min_y) and (max_x, max_y), here
//   integers. wf(b) (well-formed) says min <= max on both axes. overlaps(a, b) is the engine's test:
//   four comparisons of edges. Edges belong to the box, so boxes that only touch do overlap.
//   all_pairs gets n = b.len() boxes and returns their overlapping pairs as index pairs (i, j):
//     exact           a pair p is in out  <==>  p.0 < p.1 < n and boxes p.0 and p.1 overlap.
//                     So nothing is missed, nothing is made up, no box is paired with itself, and
//                     each pair is written with its smaller index first;
//     no duplicates   no pair is listed twice (the contact would be resolved twice).
//   The order of the pairs in out is free. Try all pairs: about n^2 / 2 tests, no cleverness.
//   Example, with boxes written [min_x, max_x] x [min_y, max_y]: box 0 = [0, 4] x [0, 4],
//   box 1 = [3, 6] x [3, 6], box 2 = [6, 8] x [0, 3]. Boxes 1 and 2 touch at the corner (6, 3), and
//   0 and 2 are apart on the x axis. The result holds (0, 1) and (1, 2), and nothing else.
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · all_pairs
  1. Start with an empty Vec. Two nested loops: the row i over all boxes, and the column j over the
     boxes after i, from i + 1.                                                                 R4
  2. Outer invariants, about the rows before i:
       exact           out holds exactly the overlapping pairs whose row is finished            R3
       no duplicates                                                                            R2
     Take the exact clause of the ensures and add one condition that says which pairs have been
     tested so far.
  3. Inner invariants, about the moment just before pair (i, j) is tested:
       exact           as in 2, but now two kinds of pairs have been tested: those in an
                       earlier row, and those in row i before column j                          R3
       no duplicates                                                                            R2
     Check it at both ends. At j = i + 1 it must say what the outer invariant says for i, and at
     j = b.len() what the outer invariant says for i + 1.                                       R4
  4. Body: the four comparisons of overlaps on b[i] and b[j], in exec code. If they hold, push.
  5. Beside the push, two proof lines: what `contains` says after a push (R1), and, before the
     push, that (i, j) is not in out yet (R2). W1 has both.                                     W1
  6. After the loops nothing is needed.
  Checkpoints (try them on a copy, with `tools/check-file <copy>`).
  - Without the `contains` line of step 5: "invariant not satisfied at end of loop body" on the
    inner exact invariant. Without the "not in out yet" line: the same message on the inner
    no-duplicates invariant.
  - Without the inner exact invariant: "invariant not satisfied at end of loop body" on the outer
    one, and "assertion failed" on the "not in out yet" line.
  - With the outer exact invariant copied unchanged into the inner loop: "invariant not satisfied at
    end of loop body" on both exact invariants.
  - With all of row i counted as tested in the inner invariant: "invariant not satisfied before
    loop" on it, and "assertion failed" on the "not in out yet" line.
  - With j starting at i (a box paired with itself), or with < for <= in a comparison (touching
    boxes missed): "invariant not satisfied at end of loop body" on the inner exact invariant.
*/
// BEGIN SPEC
#[derive(Clone, Copy)]
struct Aabb {
    min_x: i32,
    min_y: i32,
    max_x: i32,
    max_y: i32,
}

// min <= max on both axes
spec fn wf(b: Aabb) -> bool {
    b.min_x <= b.max_x && b.min_y <= b.max_y
}

// on each axis, neither box ends before the other starts
spec fn overlaps(a: Aabb, b: Aabb) -> bool {
    a.min_x <= b.max_x && b.min_x <= a.max_x && a.min_y <= b.max_y && b.min_y <= a.max_y
}

fn all_pairs(b: &Vec<Aabb>) -> (out: Vec<(usize, usize)>)
    requires
        forall|k: int| 0 <= k < b.len() ==> wf(#[trigger] b[k]),
    ensures
        forall|p: (usize, usize)| #[trigger]
            out@.contains(p) <==> p.0 < p.1 < b.len() && overlaps(b[p.0 as int], b[p.1 as int]),
        out@.no_duplicates(),
// END SPEC
{
    let mut out: Vec<(usize, usize)> = Vec::new();
    for i in 0..b.len()
        invariant
            forall|p: (usize, usize)| #[trigger]
                out@.contains(p) <==> p.0 < i && p.0 < p.1 < b.len()
                    && overlaps(b[p.0 as int], b[p.1 as int]),
            out@.no_duplicates(),
    {
        for j in i + 1..b.len()
            invariant
                // WHY: the tested pairs are all earlier rows and the first part of row i.
                forall|p: (usize, usize)| #[trigger]
                    out@.contains(p) <==> (p.0 < i || (p.0 == i && p.1 < j)) && p.0 < p.1 < b.len()
                        && overlaps(b[p.0 as int], b[p.1 as int]),
                out@.no_duplicates(),
        {
            if b[i].min_x <= b[j].max_x && b[j].min_x <= b[i].max_x
                && b[i].min_y <= b[j].max_y && b[j].min_y <= b[i].max_y
            {
                broadcast use vstd::seq_lib::group_seq_properties;
                assert(!out@.contains((i, j)));
                out.push((i, j));
            }
        }
    }
    out
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The code is two loops, one `if` and one push. All the work is in one question: at a given
    moment, which pairs have been tested? Write that as a condition on a pair p (R3), once for the
    outer loop and once for the inner loop (R4).
H2. Outer: p has been tested when p.0 < i. Inner: when p.0 < i, or when p.0 is i and p.1 < j. Each
    exact invariant is the ensures clause with that condition added on the right of <==>. Just
    before the push, the inner invariant says that (i, j) is not in out, because j < j is false:
    assert it (R2), and let the library say what a push does to `contains` (R1). W1 has the same
    two lines.
H3. inner invariant
        forall|p: (usize, usize)| #[trigger] out@.contains(p) <==>
            (p.0 < i || (p.0 == i && p.1 < j)) && p.0 < p.1 < b.len()
                && overlaps(b[p.0 as int], b[p.1 as int]),
        out@.no_duplicates(),
    before the push: broadcast use vstd::seq_lib::group_seq_properties;
                     assert(!out@.contains((i, j)));
*/
