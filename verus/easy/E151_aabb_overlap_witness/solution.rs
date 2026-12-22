// E151 | AABB overlap needs a witness | 2-3 min | exists in an ensures, witness by assert, proof block, AABB, collision detection
// GOAL
//   An AABB (axis-aligned bounding box) is a rectangle with sides parallel to the x and y axes.
//   A physics engine wraps every object in one and runs this overlap test first, before any exact
//   and slower collision test (Box2D's b2TestOverlap). Here an Aabb has i32 corners
//   (min_x, min_y) and (max_x, max_y). wf(b) (well-formed) says min <= max on both axes.
//   contains(b, x, y) says that the integer point (x, y) lies in b, edges included, so boxes that
//   only touch, at an edge or a corner, do overlap. overlaps(a, b) is the engine's formula: four
//   comparisons of edges. Compute it, and prove that it is exact: the result r is true exactly
//   when some point lies in both boxes.
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · overlap
  1. Compute the four comparisons of overlaps in exec code and keep the result in a variable r.
     This proves the first ensures, and "a common point exists ==> r" of the second.          R2
  2. Direction "r ==> a common point exists": under `if r { proof { … } }`, compute one common
     point (x, y) as two ints, each chosen by an if-else between two edges.               R2, R3
  3. Still inside that block, assert that both boxes contain (x, y).                      R1, W1
  4. Return r.
  Checkpoints (try them on a copy, with `tools/check-file <copy>`). Step 1 alone, or steps 1 and
  2 without the assert of step 3: one error, "postcondition not satisfied" on the clause
  `r <==> exists…`; in the tree `r ==> …` is marked ✘, the other direction ✔. Steps 2 and 3 without the
  `if r`: "assertion failed" at step 3. Step 1 with only the two x comparisons and the rest right:
  "assertion failed" at step 3, on the y parts. Step 1 with < for <= and the rest right:
  "postcondition not satisfied" on both clauses.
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

// the point (x, y) lies in the closed box b
spec fn contains(b: Aabb, x: int, y: int) -> bool {
    b.min_x <= x <= b.max_x && b.min_y <= y <= b.max_y
}

// on each axis, neither box ends before the other starts
spec fn overlaps(a: Aabb, b: Aabb) -> bool {
    a.min_x <= b.max_x && b.min_x <= a.max_x && a.min_y <= b.max_y && b.min_y <= a.max_y
}

fn overlap(a: Aabb, b: Aabb) -> (r: bool)
    requires
        wf(a),
        wf(b),
    ensures
        r == overlaps(a, b),
        r <==> exists|x: int, y: int| contains(a, x, y) && contains(b, x, y),
// END SPEC
{
    let r = a.min_x <= b.max_x && b.min_x <= a.max_x && a.min_y <= b.max_y && b.min_y <= a.max_y;
    if r {
        proof {
            // WHY: the verifier does not search for a common point; this one has the largest min.
            let x = if a.min_x >= b.min_x { a.min_x as int } else { b.min_x as int };
            let y = if a.min_y >= b.min_y { a.min_y as int } else { b.min_y as int };
            assert(contains(a, x, y) && contains(b, x, y));
        }
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The four comparisons are the whole computation, yet they do not verify alone: ask which
    direction of <==> still fails (R2). The verifier does not invent a point (R1).
H2. Under `if r`, build a common point in a proof block, as W1 does, on x and on y separately. The
    leftmost common x is the larger of the two left edges, by an if-else (R3); y is the same with
    the bottom edges. Then assert that both boxes contain the point (R1).
H3. let x = if a.min_x >= b.min_x { a.min_x as int } else { b.min_x as int };  (y the same way), then
    assert(contains(a, x, y) && contains(b, x, y));
*/
