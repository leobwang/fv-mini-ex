// M272 | Ray-casting polygon geofence | 15-20 min | sign-dependent cross-multiplication, by (nonlinear_arith) product bounds, parity invariant, (i + 1) % n
// GOAL
//   Is a vehicle at point p inside a polygon fence? This is the crossing test behind drone geofences
//   (PX4's Geofence::insidePolygon, adapted from W. R. Franklin's PNPOLY): send a ray from p in the
//   +x direction and count the edges it crosses; an odd count means inside. Subset modeled: one
//   polygon in the plane, no altitude and no circular fences. Changed here: integer coordinates and
//   exact arithmetic, where PX4 uses floating-point latitudes and longitudes; and PNPOLY's own
//   strict comparisons > and <, where PX4 (v1.15) has >= and <=. The second change matters only for
//   points exactly on the boundary.
//   A point is a Pt: i32 coordinates x (to the right) and y (up) in mm, each within +-(2^30 - 1).
//   The polygon has n = poly.len() >= 3 vertices, and edge k runs from poly[k] to
//   poly[(k + 1) % n], so the last edge closes the polygon.
//   crosses(a, b, p): the ray from p crosses the edge from a to b when
//     - the edge straddles the ray's height: exactly one of a, b lies strictly above p.y; and
//     - p.x < x0, where x0 = a.x + (b.x - a.x) * (p.y - a.y) / (b.y - a.y) is the x at which the
//       edge has height p.y. The spec multiplies this out by b.y - a.y, which reverses the
//       inequality when b.y < a.y. No division, so no rounding.
//   crossings(poly, p, k) counts the crossed edges among edges 0 .. k - 1. Return whether
//   crossings(poly, p, n) is odd.
//   Points on the boundary get whatever this rule says. For the square (0,0), (4,0), (4,4), (0,4):
//   (2,2) has 1 crossing, inside; (-1,2) has 2, outside; the corner (0,0) has 1, inside; the corner
//   (4,4) has 0, outside. (With PX4's >= and <= these two corners come out the other way round.)
//   Nothing in the proof needs n >= 3; it only says that poly is a polygon.
//   The coordinate range makes every product fit in i64, so i128 is banned.
// BANNED: i128
//
// GUIDE
//   Entries R1–R6 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

fn edge_crosses(a: Pt, b: Pt, p: Pt) -> (r: bool)
    requires
        in_range(a),
        in_range(b),
        in_range(p),
    ensures
        r == crosses(a, b, p),
{
    if (a.y > p.y) == (b.y > p.y) {
        return false;
    }
    let (px, py) = (p.x as i64 - a.x as i64, p.y as i64 - a.y as i64);
    let (ex, ey) = (b.x as i64 - a.x as i64, b.y as i64 - a.y as i64);
    assert(-0x4000_0000_0000_0000 < px * ey < 0x4000_0000_0000_0000) by (nonlinear_arith)
        requires
            -0x8000_0000 < px < 0x8000_0000,
            -0x8000_0000 < ey < 0x8000_0000,
    ;
    assert(-0x4000_0000_0000_0000 < ex * py < 0x4000_0000_0000_0000) by (nonlinear_arith)
        requires
            -0x8000_0000 < ex < 0x8000_0000,
            -0x8000_0000 < py < 0x8000_0000,
    ;
    if ey > 0 {
        px * ey < ex * py
    } else {
        px * ey > ex * py
    }
}

/* SKELETON · inside
  1. Write a helper fn above the spec: does the ray from p cross ONE edge, from a to b? It takes
     the three points and returns a bool. Choose its contract: its requires are what the overflow
     goals need, its ensures say exactly which bool it returns.                                 R3
  2. The helper's body. An edge that does not straddle the ray's height is not crossed. Otherwise
     take the four coordinate differences of `crosses` as i64 values, each strictly between -2^31
     and 2^31, and compare the two products; which way depends on the direction of the edge.    R2
     Before that, bound each product strictly between -2^62 and 2^62. Comparing the products adds
     no overflow goal of its own.                                                           R1, W1
  3. In `inside`: one bool, start false, and one loop: for i in 0..poly.len(). Pass i looks at
     edge i and toggles the bool when the ray crosses it.                                       R4
  4. One invariant says what the bool means after the first i edges. The others restate the facts
     from `requires` that the helper call needs.                                            R4, R6
  5. The end of edge i is the next vertex on the ring; for the last edge that is poly[0].       R5
     `crossings` unfolds one edge per pass by itself, and after the loop nothing is left to prove.
  Checkpoints (px, py, ex, ey: my names for the differences p.x - a.x, p.y - a.y, b.x - a.x,
  b.y - a.y).
  - Without the product bounds: "possible arithmetic underflow/overflow" on the comparison, with
    `px * ey < 9223372036854775808` (2^63) marked ✘. Without just the second one: the same with
    `ex * py`. Products left in i32: the same with 2147483648 (2^31). Bounds whose `requires` give
    only the upper ends: "assertion failed" on the assert.
  - The same comparison for both directions of the edge, or px < ex * py / ey (a rounded
    intercept) with both products bounded: "postcondition not satisfied" in the helper.
  - Helper without its ensures, or with `==>` in place of `==`: "invariant not satisfied at end of
    loop body" on the invariant about the bool.
  - Without that invariant: "postcondition not satisfied" on `inside`. Without a restated fact:
    "precondition not satisfied" at the helper call, with the clause of the helper's requires.
  - poly[i + 1] as the end of edge i: "precondition not satisfied" on that index and a second error
    ("precondition not satisfied" at the helper call; or, if you also restated 3 <= poly.len(),
    "invariant not satisfied at end of loop body"), with the note "not all errors may have been
    reported": Verus lists only the first failures of a loop.
  - Stopping the loop before the last edge (0..poly.len() - 1): "postcondition not satisfied" on
    `inside`.
  - The next vertex by `if i + 1 == poly.len() { 0 } else { i + 1 }`: right, but "invariant not
    satisfied at end of loop body"; R5 says why.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
#[derive(Clone, Copy)]
struct Pt {
    x: i32,
    y: i32,
}

// |p.x| and |p.y| are at most 2^30 - 1
spec fn in_range(p: Pt) -> bool {
    -0x3FFF_FFFF <= p.x <= 0x3FFF_FFFF && -0x3FFF_FFFF <= p.y <= 0x3FFF_FFFF
}

// The ray from p in the +x direction crosses the edge from a to b.
spec fn crosses(a: Pt, b: Pt, p: Pt) -> bool {
    &&& (a.y > p.y) != (b.y > p.y)
    &&& if b.y > a.y {
            (p.x - a.x) * (b.y - a.y) < (b.x - a.x) * (p.y - a.y)
        } else {
            (p.x - a.x) * (b.y - a.y) > (b.x - a.x) * (p.y - a.y)
        }
}

// How many of the edges 0 .. k - 1 the ray crosses. The last of them, edge k - 1, runs from
// poly[k - 1] to poly[k % n], where n is the number of vertices.
spec fn crossings(poly: Seq<Pt>, p: Pt, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        crossings(poly, p, k - 1) + if crosses(poly[k - 1], poly[k % poly.len() as int], p) { 1nat } else { 0nat }
    }
}

fn inside(poly: &Vec<Pt>, p: Pt) -> (r: bool)
    requires
        3 <= poly.len(),
        forall|k: int| 0 <= k < poly.len() ==> in_range(#[trigger] poly[k]),
        in_range(p),
    ensures
        r == (crossings(poly@, p, poly.len() as int) % 2 == 1),
// END SPEC
{
    let mut odd = false;
    for i in 0..poly.len()
        invariant
            forall|k: int| 0 <= k < poly.len() ==> in_range(#[trigger] poly[k]),
            in_range(p),
            odd == (crossings(poly@, p, i as int) % 2 == 1),
    {
        if edge_crosses(poly[i], poly[(i + 1) % poly.len()], p) {
            odd = !odd;
        }
    }
    odd
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Split the work: a helper that decides one edge, and a loop that only keeps a parity (R3, R4).
    All the arithmetic is in the helper, all the counting in the loop.
H2. Helper: requires the range of all three points, ensures the returned bool equals `crosses` (R3).
    Return false when both ends are on the same side of p.y; then bound the two products (R1, W1)
    and compare them, with < for an upward edge and > for a downward one (R2). Loop: the bool is
    "an odd number of the first i edges is crossed" (R4), and both range facts are restated (R6).
    Write the end of edge i with the same % as the spec (R5).
H3. let px = p.x as i64 - a.x as i64;  (likewise py; ex, ey from b)
    assert(-0x4000_0000_0000_0000 < px * ey < 0x4000_0000_0000_0000) by (nonlinear_arith)
        requires -0x8000_0000 < px < 0x8000_0000, -0x8000_0000 < ey < 0x8000_0000;
    and the same for ex * py.
    invariant odd == (crossings(poly@, p, i as int) % 2 == 1),
    the end of edge i: poly[(i + 1) % poly.len()]
*/
