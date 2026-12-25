// M273 | Convex geofence: checking waypoints suffices | 15-20 min | rational points as scaled tuples, assert forall, staged by (nonlinear_arith), trigger on a named spec fn, nested loops
// GOAL
//   PX4 v1.16 (an autopilot for drones) checks an uploaded mission against the geofence, in
//   MissionFeasibilityChecker::checkMissionAgainstGeofence. It tests only the waypoints, but the
//   drone flies the straight legs between them. For a convex fence that is enough, and here you
//   prove it. Subset modeled: one inclusion polygon (stay inside), 2-D, no altitude, no home
//   position, straight legs. Added here: the claim about the legs.
//   A point is a Pt: i32 coordinates x (east) and y (north) in mm, each within +-(2^30 - 1).
//   poly holds the 3 to 64 corners of the fence, counterclockwise and strictly convex. Edge k runs
//   from poly[k] to the next corner, and the last edge returns to poly[0].
//   Points on a leg are rational, so they are scaled: the pair v of integers with a denominator
//   den > 0 stands for the point v / den. side(poly, k, v, den) is den times the cross product of
//   edge k with the vector from its start to v / den: positive when the point is on the left of the
//   edge, 0 on its line. A point is inside if it is on the left of, or on, every edge.
//   (1) leg_inside: if both ends p and q of a leg are inside, every point of the leg is. The point
//       at the fraction t / den of the way is v = (den - t) * p + t * q, with 0 <= t <= den.
//   (2) mission_ok: return true exactly when every waypoint is inside. Then every point of every
//       leg wps[j] -> wps[j + 1] is inside too. side_at, which computes side at a waypoint, is given.
//       The coordinate range makes every product fit in i64, so i128 is banned, as in E147.
//   Example: fence (0,0), (4,0), (4,4), (0,4), leg from (1,1) to (4,2). Halfway, den = 2 and t = 1
//   give v = (5, 3), the point (2.5, 1.5). For edge 1, from (4,0) to (4,4), side is
//   0 * (3 - 2 * 0) - 4 * (5 - 2 * 4) = 12, so the point is on the left.
//   The proof never uses convexity: it is what makes "left of every edge" mean "in the polygon".
//   With a dent in the fence, "left of every edge" is stricter than "in the polygon": mission_ok would
//   still be safe, but it would reject some good missions. A real point-in-polygon test accepts
//   those, but then a leg between two accepted waypoints can leave the polygon.
//   Two sittings: finish leg_inside, the geometry, first. Then take mission_ok, the checked code.
// BANNED: i128
//
// GUIDE
//   Entries R1–R6 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below with a hole has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// One coordinate of side at the leg point, split into the parts of the two endpoints.
proof fn blend(d: int, c: int, m: int, n: int, s: int, t: int)
    ensures
        d * ((s * m + t * n) - (s + t) * c) == s * (d * (m - c)) + t * (d * (n - c)),
{
    assert((s * m + t * n) - (s + t) * c == s * (m - c) + t * (n - c)) by (nonlinear_arith);
    assert(d * (s * (m - c) + t * (n - c)) == s * (d * (m - c)) + t * (d * (n - c))) by (nonlinear_arith);
}

/* SKELETON · leg_inside
  Call the ends of edge k a (its start) and b, and let (dx, dy) = b - a.
  1. The claim is a `forall` over the edges: prove it for one arbitrary edge k.             R2
  2. The two hypotheses are `forall`s as well. Make them speak about this k: once for p, once
     for q.                                                                                 R1
  3. The idea: side at v is (den - t) times side at p plus t times side at q. Prove this one
     coordinate at a time. The y part of side at v is dx * (v.1 - den * a.y), and it splits into
     (den - t) * … + t * …; the x part has the same form. So write one helper proof fn above the
     spec, over plain ints, and call it twice. One assert proves it. Two smaller ones are the safer
     habit: first the difference in the parentheses, then the factor in front.          R3, W1
  4. Signs: a weight >= 0 times a side >= 0 is >= 0, once for p and once for q. State each with the
     weight already multiplied into both products of side, so that it fits step 3.      R4, W1
  Checkpoints.
  - Step 1 with an empty block: "assertion failed" on `side(poly, k, v, den) >= 0`. The same error if
    one of the two helper calls is missing, or one sign fact, or if a sign fact is stated as
    weight * (product - product).
  - Without step 2: "requires not satisfied" in both sign asserts, on the fact that side is >= 0.
    The same if you write `==>` for `implies` in step 1: then 0 <= k < poly.len() is not known.
  - The helper with an empty body, or with only one of the two smaller asserts: "postcondition not
    satisfied" in the helper.
  - The whole identity of step 3 (both coordinates) in one nonlinear_arith assert: Verus works for
    up to a minute, then "Resource limit (rlimit) exceeded".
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

// A waypoint as a scaled point with den = 1.
spec fn at(p: Pt) -> (int, int) {
    (p.x as int, p.y as int)
}

// den times the cross product of edge k with the vector from its start to the point v / den:
// positive when the point is to the left of the edge.
spec fn side(poly: Seq<Pt>, k: int, v: (int, int), den: int) -> int {
    let a = poly[k];
    let b = poly[(k + 1) % (poly.len() as int)];
    (b.x - a.x) * (v.1 - den * a.y) - (b.y - a.y) * (v.0 - den * a.x)
}

// Every vertex that is not on edge k is strictly to its left, for every k.
spec fn convex_ccw(poly: Seq<Pt>) -> bool {
    forall|k: int, j: int|
        0 <= k < poly.len() && 0 <= j < poly.len() && j != k && j != (k + 1) % (poly.len() as int)
            ==> #[trigger] side(poly, k, at(poly[j]), 1) > 0
}

// The point v / den is inside the fence or on its boundary.
spec fn inside(poly: Seq<Pt>, v: (int, int), den: int) -> bool {
    forall|k: int| 0 <= k < poly.len() ==> #[trigger] side(poly, k, v, den) >= 0
}

// v / den is the point of the leg from p to q at the fraction t / den of the way.
spec fn on_leg(p: Pt, q: Pt, v: (int, int), den: int, t: int) -> bool {
    &&& den > 0
    &&& 0 <= t <= den
    &&& v.0 == (den - t) * p.x + t * q.x
    &&& v.1 == (den - t) * p.y + t * q.y
}

proof fn leg_inside(poly: Seq<Pt>, p: Pt, q: Pt, v: (int, int), den: int, t: int)
    requires
        inside(poly, at(p), 1),
        inside(poly, at(q), 1),
        on_leg(p, q, v, den, t),
    ensures
        inside(poly, v, den),
// END SPEC
{
    assert forall|k: int| 0 <= k < poly.len() implies #[trigger] side(poly, k, v, den) >= 0 by {
        let (sp, sq) = (side(poly, k, at(p), 1), side(poly, k, at(q), 1));
        let (a, b) = (poly[k], poly[(k + 1) % (poly.len() as int)]);
        let (dx, dy) = (b.x - a.x, b.y - a.y);
        blend(dx, a.y as int, p.y as int, q.y as int, den - t, t);
        blend(dy, a.x as int, p.x as int, q.x as int, den - t, t);
        assert((den - t) * (dx * (p.y - a.y)) - (den - t) * (dy * (p.x - a.x)) >= 0) by (nonlinear_arith)
            requires den - t >= 0, dx * (p.y - a.y) - dy * (p.x - a.x) >= 0;
        assert(t * (dx * (q.y - a.y)) - t * (dy * (q.x - a.x)) >= 0) by (nonlinear_arith)
            requires t >= 0, dx * (q.y - a.y) - dy * (q.x - a.x) >= 0;
    }
}

/* SKELETON · mission_ok
  side_at below is given and verified: it computes side at a waypoint in i64 (E147 explains the
  method; you do not need it here), so there is no arithmetic left to do.
  1. Two nested loops: every waypoint against every edge. Return false at the first waypoint that
     is on the wrong side of an edge. That return needs no proof step.                      R5
  2. Outer invariant: what the finished passes have shown about the waypoints before this one.
     Inner invariant: what the finished passes have shown about the current waypoint.       R5
  3. Inside a loop only its own invariant is known, and the inner loop does not see the outer one
     either. Restate what the call of side_at and the reads need, in both loops.            R6
  4. After the loops the first ensures is done. The second one is a `forall` with four bound
     variables: prove it for arbitrary ones with the lemma above.                           R2
  Checkpoints.
  - No outer invariant about the earlier waypoints: "postcondition not satisfied" on `r <==> …`, and
    "precondition not satisfied" at the lemma call. No inner one: "invariant not satisfied at end of
    loop body" on the outer one.
  - A fact restated in the outer loop only: "precondition not satisfied" at the call of side_at.
    Restated in the inner loop only: "invariant not satisfied before loop" on the inner one.
  - wps[…] read in the inner loop without the range of the outer index: "precondition not satisfied"
    twice on that line, once for the read itself and once for in_range in the call of side_at.
  - `<= 0` as the test: "postcondition not satisfied" on `r <==> …` (the boundary is inside).
  - Without step 4: "postcondition not satisfied" on the second ensures only. With `==>` for `implies`
    in step 4: "precondition not satisfied" at the lemma call.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
// Given: side at a waypoint, computed in i64 without overflow.
fn side_at(poly: &Vec<Pt>, k: usize, p: Pt) -> (s: i64)
    requires
        k < poly.len() <= 64,
        forall|i: int| 0 <= i < poly.len() ==> in_range(#[trigger] poly[i]),
        in_range(p),
    ensures
        s == side(poly@, k as int, at(p), 1),
{
    let a = poly[k];
    let b = poly[(k + 1) % poly.len()];
    let (dx, dy) = (b.x as i64 - a.x as i64, b.y as i64 - a.y as i64);
    let (ux, uy) = (p.x as i64 - a.x as i64, p.y as i64 - a.y as i64);
    assert(-0x4000_0000_0000_0000 < dx * uy < 0x4000_0000_0000_0000) by (nonlinear_arith)
        requires -0x8000_0000 < dx < 0x8000_0000, -0x8000_0000 < uy < 0x8000_0000;
    assert(-0x4000_0000_0000_0000 < dy * ux < 0x4000_0000_0000_0000) by (nonlinear_arith)
        requires -0x8000_0000 < dy < 0x8000_0000, -0x8000_0000 < ux < 0x8000_0000;
    dx * uy - dy * ux
}

fn mission_ok(poly: &Vec<Pt>, wps: &Vec<Pt>) -> (r: bool)
    requires
        3 <= poly.len() <= 64,
        convex_ccw(poly@),
        forall|k: int| 0 <= k < poly.len() ==> in_range(#[trigger] poly[k]),
        forall|j: int| 0 <= j < wps.len() ==> in_range(#[trigger] wps[j]),
    ensures
        r <==> forall|j: int| 0 <= j < wps.len() ==> inside(poly@, at(#[trigger] wps[j]), 1),
        r ==> forall|j: int, v: (int, int), den: int, t: int|
            0 <= j < wps.len() - 1 && #[trigger] on_leg(wps[j], wps[j + 1], v, den, t)
                ==> inside(poly@, v, den),
// END SPEC
{
    for j in 0..wps.len()
        invariant
            poly.len() <= 64,
            forall|k: int| 0 <= k < poly.len() ==> in_range(#[trigger] poly[k]),
            forall|i: int| 0 <= i < wps.len() ==> in_range(#[trigger] wps[i]),
            forall|i: int| 0 <= i < j ==> inside(poly@, at(#[trigger] wps[i]), 1),
    {
        for k in 0..poly.len()
            invariant
                j < wps.len(),
                poly.len() <= 64,
                forall|i: int| 0 <= i < poly.len() ==> in_range(#[trigger] poly[i]),
                forall|i: int| 0 <= i < wps.len() ==> in_range(#[trigger] wps[i]),
                forall|i: int| 0 <= i < k ==> #[trigger] side(poly@, i, at(wps[j as int]), 1) >= 0,
        {
            if side_at(poly, k, wps[j]) < 0 {
                return false;
            }
        }
    }
    proof {
        assert forall|j: int, v: (int, int), den: int, t: int|
            0 <= j < wps.len() - 1 && #[trigger] on_leg(wps[j], wps[j + 1], v, den, t)
                implies inside(poly@, v, den) by {
            leg_inside(poly@, wps[j], wps[j + 1], v, den, t);
        }
    }
    true
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. leg_inside: side is linear in the point, so the value at a blend of p and q is the blend of the two
    values (W1, with a second coordinate). mission_ok: a double scan (R5, R6), then one call of
    leg_inside for an arbitrary leg point (R2).
H2. leg_inside: for an arbitrary k (R2), name side at p and at q (R1). Helper: with the weights s and t,
    d * (blend of m and n, minus (s + t) * c) is s * (d * (m - c)) + t * (d * (n - c)), in one assert
    or in two smaller steps (R3). Call it with d = dx, c = a.y and with d = dy, c = a.x, both with
    s = den - t. Then two sign facts (R4). mission_ok: the outer invariant says inside for the
    waypoints before j, the inner one says side >= 0 for the edges before k (R5); the ranges and
    in_range are restated in both loops (R6).
H3. helper, in two smaller asserts, each by (nonlinear_arith):
      (s * m + t * n) - (s + t) * c == s * (m - c) + t * (n - c)
      d * (s * (m - c) + t * (n - c)) == s * (d * (m - c)) + t * (d * (n - c))
    sign fact for p: (den - t) * (dx * (p.y - a.y)) - (den - t) * (dy * (p.x - a.x)) >= 0
    inner invariant: j < wps.len(),
      forall|i: int| 0 <= i < k ==> #[trigger] side(poly@, i, at(wps[j as int]), 1) >= 0,
    after the loops: proof { assert forall|j: int, v: (int, int), den: int, t: int| … implies
      inside(poly@, v, den) by { leg_inside(poly@, wps[j], wps[j + 1], v, den, t); } }
*/
