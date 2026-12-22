// H150 | Exact segment intersection, collinear cases included | 1.5-2 h | exists with scaled rational witnesses, choose, staged nonlinear_arith identities, orientation signs, soundness and completeness, symmetry
// GOAL
//   Does the robot's step from p1 to p2 hit the wall from p3 to p4? A 2-D robot simulator or path
//   planner whose walls are line segments has to answer this. The test is SEGMENTS-INTERSECT from
//   CLRS (Cormen et al., "Introduction to Algorithms", the chapter on computational geometry).
//   Modeled: one straight step and one straight wall, a yes/no answer; left out: the robot's radius,
//   curved motion, and where the hit is. Added: every special case counts. Segments that only touch,
//   segments on the same line that overlap, and segments of length zero (a robot standing still, a
//   post) must all get the right answer.
//   A point is a Pt: i32 coordinates x (to the right) and y (up) in mm, each within +-(2^30 - 1).
//   Two segments intersect when they have a common point. Its coordinates may be fractions, so the
//   spec multiplies them out: is_common(p1, p2, p3, p4, den, t, s), for integers den > 0 and
//   0 <= t, s <= den, says that the point t/den of the way from p1 to p2 equals the point s/den of
//   the way from p3 to p4. common_point(p1, p2, p3, p4) says that such den, t, s exist. Implement
//   segments_intersect, which returns true exactly when common_point holds.
//   Examples: (0,0)-(4,4) and (0,4)-(4,0) cross at (2,2): den = 2, t = 1, s = 1. (0,0)-(4,0) and
//   (2,0)-(6,0) overlap; (2,0) is common: den = 2, t = 1, s = 0. (0,0)-(2,0) and (4,0)-(6,0) are on
//   one line and have no common point.
//   The spec does not mention orientations: that the CLRS test is right is what you prove. The
//   coordinate range makes every cross product fit in i64, so i128 is banned.
// BANNED: i128
//
// GUIDE
//   Entries R1–R9 and worked combinations W1, W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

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

// The point t/den of the way from p1 to p2 is the point s/den of the way from p3 to p4
// (both sides multiplied by den, so everything is an integer).
spec fn is_common(p1: Pt, p2: Pt, p3: Pt, p4: Pt, den: int, t: int, s: int) -> bool {
    &&& den > 0
    &&& 0 <= t <= den
    &&& 0 <= s <= den
    &&& den * p1.x + t * (p2.x - p1.x) == den * p3.x + s * (p4.x - p3.x)
    &&& den * p1.y + t * (p2.y - p1.y) == den * p3.y + s * (p4.y - p3.y)
}

// Some point with rational coordinates lies on both segments.
spec fn common_point(p1: Pt, p2: Pt, p3: Pt, p4: Pt) -> bool {
    exists|den: int, t: int, s: int| #[trigger] is_common(p1, p2, p3, p4, den, t, s)
}
// END SPEC

// ---- given: vocabulary for the milestones, and E147's orientation test, already proved ------------
// (not frozen: use it, change it or delete it)

// Twice the signed area of the triangle o, a, b: positive when b is to the left of the line o -> a,
// negative when it is to the right, 0 when it is on the line (or o and a are the same point).
spec fn cross(o: Pt, a: Pt, b: Pt) -> int {
    (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x)
}

// One of a, b is negative and the other is positive.
spec fn opposite(a: int, b: int) -> bool {
    a < 0 < b || b < 0 < a
}

// c lies between a and b, ends included, whichever of a and b is smaller.
spec fn between(a: int, b: int, c: int) -> bool {
    a <= c <= b || b <= c <= a
}

// p is on the line through a and b, and inside the bounding box of a and b.
spec fn on_segment(a: Pt, b: Pt, p: Pt) -> bool {
    &&& cross(a, b, p) == 0
    &&& between(a.x as int, b.x as int, p.x as int)
    &&& between(a.y as int, b.y as int, p.y as int)
}

#[derive(Clone, Copy)]
enum Orient {
    Ccw,
    Cw,
    Collinear,
}

fn orient(o: Pt, a: Pt, b: Pt) -> (r: Orient)
    requires
        in_range(o),
        in_range(a),
        in_range(b),
    ensures
        r is Ccw <==> cross(o, a, b) > 0,
        r is Cw <==> cross(o, a, b) < 0,
{
    let ux = a.x as i64 - o.x as i64;
    let uy = a.y as i64 - o.y as i64;
    let vx = b.x as i64 - o.x as i64;
    let vy = b.y as i64 - o.y as i64;
    assert(-0x4000_0000_0000_0000 < ux * vy < 0x4000_0000_0000_0000) by (nonlinear_arith)
        requires -0x8000_0000 < ux < 0x8000_0000, -0x8000_0000 < vy < 0x8000_0000;
    assert(-0x4000_0000_0000_0000 < uy * vx < 0x4000_0000_0000_0000) by (nonlinear_arith)
        requires -0x8000_0000 < uy < 0x8000_0000, -0x8000_0000 < vx < 0x8000_0000;
    let c = ux * vy - uy * vx;
    if c > 0 {
        Orient::Ccw
    } else if c < 0 {
        Orient::Cw
    } else {
        Orient::Collinear
    }
}

// ---- milestones ------------------------------------------------------------------------------
// MILESTONE (optional: change or delete)
// Walking from p to q changes the cross product by an amount that depends only on q - p.
proof fn lemma_side_gap(o: Pt, a: Pt, p: Pt, q: Pt)
    ensures
        cross(o, a, q) - cross(o, a, p) == (a.x - o.x) * (q.y - p.y) - (a.y - o.y) * (q.x - p.x),
{
    let (ux, uy) = (a.x - o.x, a.y - o.y);
    assert(ux * (q.y - o.y) - ux * (p.y - o.y) == ux * (q.y - p.y)) by (nonlinear_arith);
    assert(uy * (q.x - o.x) - uy * (p.x - o.x) == uy * (q.x - p.x)) by (nonlinear_arith);
}

// MILESTONE (optional: change or delete)
// Proper crossing: each segment has its ends strictly on opposite sides of the other's line.
proof fn lemma_cramer(p1: Pt, p2: Pt, p3: Pt, p4: Pt)
    requires
        opposite(cross(p3, p4, p1), cross(p3, p4, p2)),
        opposite(cross(p1, p2, p3), cross(p1, p2, p4)),
    ensures
        common_point(p1, p2, p3, p4),
{
    let (ux, uy) = (p2.x - p1.x, p2.y - p1.y);
    let (vx, vy) = (p4.x - p3.x, p4.y - p3.y);
    let (cx, cy) = (p3.x - p1.x, p3.y - p1.y);
    let d = ux * vy - uy * vx;
    let (t, s) = (cross(p3, p4, p1), -cross(p1, p2, p3));
    // the signs of d, t and s, and 0 < t/d < 1, 0 < s/d < 1
    lemma_side_gap(p1, p2, p3, p4);
    lemma_side_gap(p3, p4, p1, p2);
    // t * u == d * c + s * v, one coordinate at a time
    assert(t == vy * cx - vx * cy) by (nonlinear_arith) requires t == vx * -cy - vy * -cx;
    assert(t * ux == d * cx + s * vx) by (nonlinear_arith)
        requires t == vy * cx - vx * cy, s == -(ux * cy - uy * cx), d == ux * vy - uy * vx;
    assert(t * uy == d * cy + s * vy) by (nonlinear_arith)
        requires t == vy * cx - vx * cy, s == -(ux * cy - uy * cx), d == ux * vy - uy * vx;
    assert(d * cx == d * p3.x - d * p1.x) by (nonlinear_arith) requires cx == p3.x - p1.x;
    assert(d * cy == d * p3.y - d * p1.y) by (nonlinear_arith) requires cy == p3.y - p1.y;
    if d > 0 {
        assert(is_common(p1, p2, p3, p4, d, t, s));
    } else {
        assert(-d * p1.x + -t * ux == -d * p3.x + -s * vx) by (nonlinear_arith)
            requires d * p1.x + t * ux == d * p3.x + s * vx;
        assert(-d * p1.y + -t * uy == -d * p3.y + -s * vy) by (nonlinear_arith)
            requires d * p1.y + t * uy == d * p3.y + s * vy;
        assert(is_common(p1, p2, p3, p4, -d, -t, -s));
    }
}

// Exchange the two axes.
spec fn flip(p: Pt) -> Pt {
    Pt { x: p.y, y: p.x }
}

// p is on the line a b, which is not vertical, and between a and b in x: p is r.1/r.0 of the way
// from a to b.
proof fn lemma_scale(a: Pt, b: Pt, p: Pt) -> (r: (int, int))
    requires
        cross(a, b, p) == 0,
        a.x != b.x,
        between(a.x as int, b.x as int, p.x as int),
    ensures
        r.0 > 0,
        0 <= r.1 <= r.0,
        r.0 * p.x == r.0 * a.x + r.1 * (b.x - a.x),
        r.0 * p.y == r.0 * a.y + r.1 * (b.y - a.y),
{
    let (ux, uy, vx, vy) = (b.x - a.x, b.y - a.y, p.x - a.x, p.y - a.y);
    let (den, t) = if ux > 0 { (ux, vx) } else { (-ux, -vx) };
    assert(den * vx == t * ux && den * vy == t * uy) by (nonlinear_arith)
        requires den == ux && t == vx || den == -ux && t == -vx, ux * vy == uy * vx;
    assert(den * vx == den * p.x - den * a.x) by (nonlinear_arith) requires vx == p.x - a.x;
    assert(den * vy == den * p.y - den * a.y) by (nonlinear_arith) requires vy == p.y - a.y;
    (den, t)
}

// MILESTONE (optional: change or delete)
// An endpoint of one segment lies on the other segment.
proof fn lemma_on_segment_witness(p1: Pt, p2: Pt, p3: Pt, p4: Pt)
    requires
        on_segment(p3, p4, p1),
    ensures
        common_point(p1, p2, p3, p4),
{
    if p3.x != p4.x {
        let (den, s) = lemma_scale(p3, p4, p1);
        assert(is_common(p1, p2, p3, p4, den, 0, s));
    } else if p3.y != p4.y {
        let (den, s) = lemma_scale(flip(p3), flip(p4), flip(p1));
        assert(is_common(p1, p2, p3, p4, den, 0, s));
    } else {
        assert(is_common(p1, p2, p3, p4, 1, 0, 0));
    }
}

// MILESTONE (optional: change or delete)
// A common point, t/den of the way from p1 to p2, is on the line p3 p4. So the cross products of
// p1 and p2 with that line, weighted by den - t and t, cancel.
proof fn lemma_weighted_sides(p1: Pt, p2: Pt, p3: Pt, p4: Pt, den: int, t: int, s: int)
    requires
        is_common(p1, p2, p3, p4, den, t, s),
    ensures
        (den - t) * cross(p3, p4, p1) + t * cross(p3, p4, p2) == 0,
{
    let (vx, vy) = (p4.x - p3.x, p4.y - p3.y);
    let (x1, y1, x2, y2) = (p1.x - p3.x, p1.y - p3.y, p2.x - p3.x, p2.y - p3.y);
    let w = den - t;
    // (ex, ey) = den * (common point - p3), which is s * (p4 - p3)
    let (ex, ey) = (w * x1 + t * x2, w * y1 + t * y2);
    assert(ex == s * vx) by (nonlinear_arith)
        requires ex == (den - t) * x1 + t * x2, x1 == p1.x - p3.x, x2 == p2.x - p3.x,
            den * p1.x + t * (p2.x - p1.x) == den * p3.x + s * vx;
    assert(ey == s * vy) by (nonlinear_arith)
        requires ey == (den - t) * y1 + t * y2, y1 == p1.y - p3.y, y2 == p2.y - p3.y,
            den * p1.y + t * (p2.y - p1.y) == den * p3.y + s * vy;
    assert(vx * ey == vy * ex) by (nonlinear_arith) requires ex == s * vx, ey == s * vy;
    // WHY: the same fact in one step, with ex and ey written out, does not finish.
    assert(w * (vx * y1 - vy * x1) == vx * (w * y1) - vy * (w * x1)) by (nonlinear_arith);
    assert(t * (vx * y2 - vy * x2) == vx * (t * y2) - vy * (t * x2)) by (nonlinear_arith);
    assert(vx * ey == vx * (w * y1) + vx * (t * y2)) by (nonlinear_arith)
        requires ey == w * y1 + t * y2;
    assert(vy * ex == vy * (w * x1) + vy * (t * x2)) by (nonlinear_arith)
        requires ex == w * x1 + t * x2;
}

// c is t/den of the way from a to b, so it is between them.
proof fn lemma_between(den: int, t: int, a: int, b: int, c: int)
    requires
        den > 0,
        0 <= t <= den,
        den * c == den * a + t * (b - a),
    ensures
        between(a, b, c),
{
    assert(a <= c <= b || b <= c <= a) by (nonlinear_arith)
        requires den > 0, 0 <= t <= den, den * c == den * a + t * (b - a);
}

// lemma_collinear_overlap when at least one of the segments is not vertical.
proof fn lemma_overlap_x(p1: Pt, p2: Pt, p3: Pt, p4: Pt, den: int, t: int, s: int)
    requires
        is_common(p1, p2, p3, p4, den, t, s),
        cross(p3, p4, p1) == 0,
        cross(p3, p4, p2) == 0,
        cross(p1, p2, p3) == 0,
        cross(p1, p2, p4) == 0,
        p1.x != p2.x || p3.x != p4.x,
    ensures
        on_segment(p3, p4, p1) || on_segment(p3, p4, p2)
            || on_segment(p1, p2, p3) || on_segment(p1, p2, p4),
{
    let (x1, x2, x3, x4) = (p1.x as int, p2.x as int, p3.x as int, p4.x as int);
    // m = den * (x of the common point) is in both x ranges
    let m = den * x1 + t * (x2 - x1);
    assert(den * x1 <= m <= den * x2 || den * x2 <= m <= den * x1) by (nonlinear_arith)
        requires 0 <= t <= den, m == den * x1 + t * (x2 - x1);
    assert(den * x3 <= m <= den * x4 || den * x4 <= m <= den * x3) by (nonlinear_arith)
        requires 0 <= s <= den, m == den * x3 + s * (x4 - x3);
    // two ranges that share a point: an end of one is in the other
    assert({
        ||| x3 != x4 && (x3 <= x1 <= x4 || x4 <= x1 <= x3)
        ||| x3 != x4 && (x3 <= x2 <= x4 || x4 <= x2 <= x3)
        ||| x1 != x2 && (x1 <= x3 <= x2 || x2 <= x3 <= x1)
        ||| x1 != x2 && (x1 <= x4 <= x2 || x2 <= x4 <= x1)
    }) by (nonlinear_arith)
        requires den > 0, x1 != x2 || x3 != x4,
            den * x1 <= m <= den * x2 || den * x2 <= m <= den * x1,
            den * x3 <= m <= den * x4 || den * x4 <= m <= den * x3;
    let (a, b, p) = if x3 != x4 && between(x3, x4, x1) {
        (p3, p4, p1)
    } else if x3 != x4 && between(x3, x4, x2) {
        (p3, p4, p2)
    } else if x1 != x2 && between(x1, x2, x3) {
        (p1, p2, p3)
    } else {
        (p1, p2, p4)
    };
    // on that segment's line, x between the ends gives y between the ends
    let (d, k) = lemma_scale(a, b, p);
    lemma_between(d, k, a.y as int, b.y as int, p.y as int);
}

// MILESTONE (optional: change or delete)
// All four points on one line, and a common point: an endpoint of one segment lies on the other.
proof fn lemma_collinear_overlap(p1: Pt, p2: Pt, p3: Pt, p4: Pt, den: int, t: int, s: int)
    requires
        is_common(p1, p2, p3, p4, den, t, s),
        cross(p3, p4, p1) == 0,
        cross(p3, p4, p2) == 0,
        cross(p1, p2, p3) == 0,
        cross(p1, p2, p4) == 0,
    ensures
        on_segment(p3, p4, p1) || on_segment(p3, p4, p2)
            || on_segment(p1, p2, p3) || on_segment(p1, p2, p4),
{
    if p1.x != p2.x || p3.x != p4.x {
        lemma_overlap_x(p1, p2, p3, p4, den, t, s);
    } else if p1.y != p2.y || p3.y != p4.y {
        lemma_overlap_x(flip(p1), flip(p2), flip(p3), flip(p4), den, t, s);
    } else {
        // both segments are single points
        assert(p1.x == p3.x) by (nonlinear_arith)
            requires den > 0, p1.x == p2.x, p3.x == p4.x,
                den * p1.x + t * (p2.x - p1.x) == den * p3.x + s * (p4.x - p3.x);
        assert(p1.y == p3.y) by (nonlinear_arith)
            requires den > 0, p1.y == p2.y, p3.y == p4.y,
                den * p1.y + t * (p2.y - p1.y) == den * p3.y + s * (p4.y - p3.y);
    }
}

// ---- symmetry: reverse one segment, or exchange the two ----------------------------------------
proof fn lemma_reverse(p1: Pt, p2: Pt, p3: Pt, p4: Pt, den: int, t: int, s: int)
    requires
        is_common(p1, p2, p3, p4, den, t, s),
    ensures
        is_common(p2, p1, p3, p4, den, den - t, s),
{
    assert(den * p1.x + t * (p2.x - p1.x) == den * p2.x + (den - t) * (p1.x - p2.x)) by (nonlinear_arith);
    assert(den * p1.y + t * (p2.y - p1.y) == den * p2.y + (den - t) * (p1.y - p2.y)) by (nonlinear_arith);
}

proof fn lemma_symmetry(p1: Pt, p2: Pt, p3: Pt, p4: Pt)
    requires
        common_point(p1, p2, p3, p4),
    ensures
        common_point(p2, p1, p3, p4),
        common_point(p3, p4, p1, p2),
{
    let (den, t, s) = choose|den: int, t: int, s: int| #[trigger] is_common(p1, p2, p3, p4, den, t, s);
    lemma_reverse(p1, p2, p3, p4, den, t, s);
    assert(is_common(p3, p4, p1, p2, den, s, t));
}

// ---- completeness: a common point makes one of the five tests true -------------------------------
// The common point is p1 itself.
proof fn lemma_at_end(p1: Pt, p2: Pt, p3: Pt, p4: Pt, den: int, s: int)
    requires
        is_common(p1, p2, p3, p4, den, 0, s),
    ensures
        on_segment(p3, p4, p1),
{
    let (o1, o2) = (cross(p3, p4, p1), cross(p3, p4, p2));
    lemma_weighted_sides(p1, p2, p3, p4, den, 0, s);
    assert(o1 == 0) by (nonlinear_arith) requires den > 0, (den - 0) * o1 + 0 * o2 == 0;
    lemma_between(den, s, p3.x as int, p4.x as int, p1.x as int);
    lemma_between(den, s, p3.y as int, p4.y as int, p1.y as int);
}

proof fn lemma_complete(p1: Pt, p2: Pt, p3: Pt, p4: Pt)
    requires
        common_point(p1, p2, p3, p4),
    ensures
        ({
            ||| opposite(cross(p3, p4, p1), cross(p3, p4, p2))
                && opposite(cross(p1, p2, p3), cross(p1, p2, p4))
            ||| on_segment(p3, p4, p1)
            ||| on_segment(p3, p4, p2)
            ||| on_segment(p1, p2, p3)
            ||| on_segment(p1, p2, p4)
        }),
{
    let (den, t, s) = choose|den: int, t: int, s: int| #[trigger] is_common(p1, p2, p3, p4, den, t, s);
    lemma_reverse(p1, p2, p3, p4, den, t, s);
    lemma_reverse(p3, p4, p1, p2, den, s, t);
    if t == 0 {
        lemma_at_end(p1, p2, p3, p4, den, s);
    } else if t == den {
        lemma_at_end(p2, p1, p3, p4, den, s);
    } else if s == 0 {
        lemma_at_end(p3, p4, p1, p2, den, t);
    } else if s == den {
        lemma_at_end(p4, p3, p1, p2, den, t);
    } else {
        // strictly inside both segments: the two sides are opposite, or both 0
        let (o1, o2) = (cross(p3, p4, p1), cross(p3, p4, p2));
        let (o3, o4) = (cross(p1, p2, p3), cross(p1, p2, p4));
        lemma_weighted_sides(p1, p2, p3, p4, den, t, s);
        lemma_weighted_sides(p3, p4, p1, p2, den, s, t);
        assert(o1 < 0 < o2 || o2 < 0 < o1 || o1 == 0 && o2 == 0) by (nonlinear_arith)
            requires 0 < t < den, (den - t) * o1 + t * o2 == 0;
        assert(o3 < 0 < o4 || o4 < 0 < o3 || o3 == 0 && o4 == 0) by (nonlinear_arith)
            requires 0 < s < den, (den - s) * o3 + s * o4 == 0;
        // o1 - o2 == o4 - o3, so one pair is 0 only when the other is
        lemma_side_gap(p3, p4, p1, p2);
        lemma_side_gap(p1, p2, p3, p4);
        if o1 == 0 && o2 == 0 {
            lemma_collinear_overlap(p1, p2, p3, p4, den, t, s);
        }
    }
}

// ---- the two tests -------------------------------------------------------------------------------
fn splits(a: Pt, b: Pt, p: Pt, q: Pt) -> (r: bool)
    requires
        in_range(a),
        in_range(b),
        in_range(p),
        in_range(q),
    ensures
        r == opposite(cross(a, b, p), cross(a, b, q)),
{
    // WHY: compare the signs. The product of two cross products does not fit in i64.
    match (orient(a, b, p), orient(a, b, q)) {
        (Orient::Ccw, Orient::Cw) | (Orient::Cw, Orient::Ccw) => true,
        _ => false,
    }
}

fn touches(a: Pt, b: Pt, p: Pt) -> (r: bool)
    requires
        in_range(a),
        in_range(b),
        in_range(p),
    ensures
        r == on_segment(a, b, p),
{
    let on_line = match orient(a, b, p) {
        Orient::Collinear => true,
        _ => false,
    };
    on_line && ((a.x <= p.x && p.x <= b.x) || (b.x <= p.x && p.x <= a.x))
        && ((a.y <= p.y && p.y <= b.y) || (b.y <= p.y && p.y <= a.y))
}

/* SKELETON · segments_intersect
  The answer is true in five cases: a proper crossing (each segment has its ends strictly on
  opposite sides of the other's line), or one of the four endpoints lies on the other segment. The
  code is short; the proof is the exercise. `r <==> common_point(…)` has two halves (W1).
  1. Code. Two helper fns on top of `orient`: one returns whether two points are strictly on
     opposite sides of a line, one whether a point is on a segment. Their ensures say so with
     `opposite` and `on_segment`. Compare orientations, never products of cross products.       R9
  2. r true ==> common point. Proper crossing: milestone lemma_cramer. Endpoint: milestone
     lemma_on_segment_witness, which speaks about p1 only. The other three endpoints are the same
     case after reversing a segment or exchanging the two, so write a symmetry lemma.        R6, R7
  3. common point ==> r true. Assume it and open it (R8, R6), then ask where the point is:
       at an end of a segment      that endpoint passes its test. One lemma, used four times: state
                                   the reversal of a segment also for a given den, t, s        R6
       strictly inside both        milestone lemma_weighted_sides, once per segment, says how the
                                   signs on the two sides of each line go together              R5
     The signs leave the proper crossing or a case where cross products are 0. Milestone
     lemma_collinear_overlap settles it, but it wants all four to be 0. Why are they? Call
     lemma_side_gap once per line and compare the two differences.
  4. The milestones, in the order of the file.
       lemma_side_gap              multiply out, one coordinate at a time                       R2
       lemma_cramer                name the differences of the coordinates; den, t and s are three
                                   cross products (up to sign); one identity per coordinate, then
                                   both signs of den                                    R2, R3, R1
       lemma_on_segment_witness    den is the extent of the wall p3 p4 along an axis where it is
                                   not 0, up to sign; what if both are 0?               R1, R3, R7
       lemma_weighted_sides        take coordinates relative to p3 and eliminate s, then regroup
                                                                                            W2, R2
       lemma_collinear_overlap     look at x alone: a point part of the way from a to b is between
                                   them, so the common point is in both x ranges, and an end of one
                                   range is in the other. Then y, for that endpoint: its own lemma,
                                   on a line that is not vertical. When does x say nothing? R4, R7
  Checkpoints (try them on a copy of this file: tools/check-file <copy>).
  - The code of step 1 with no proof: "postcondition not satisfied" on r <==> common_point(…),
    with common_point(…) and r both marked ✘. The same error when the code leaves out one of the
    five cases, whatever the proof says.
  - A point-on-segment helper that only tests for Collinear, or only one of the two ranges:
    "postcondition not satisfied" in that helper.
  - Two cross products o1, o2 in i64 and the test o1 * o2 < 0: "possible arithmetic
    underflow/overflow", with both bounds marked ✘, `-9223372036854775808 <= o1 * o2` and
    `o1 * o2 < 9223372036854775808` (2^63). In a helper that promises `opposite(…)`, also
    "postcondition not satisfied".
  - Without lemma_cramer, without lemma_on_segment_witness, or without turning its result back by
    symmetry: "postcondition not satisfied" on r <==> common_point(…), common_point(…) marked ✘.
    If this half is a lemma of its own, the same error is on that lemma's common_point(…), and
    nothing in its tree is marked ✘.
  - lemma_collinear_overlap called when only the first two cross products are known to be 0:
    "precondition not satisfied" on cross(p1, p2, p3) == 0. A lemma that states "one of the five
    cases holds" then also fails its own postcondition, for the same missing fact.
  - In lemma_cramer, one is_common assert for both signs of den: "assertion failed", `d > 0` marked
    ✘ (d: the cross product used as den, before its sign is fixed).
  - In lemma_cramer or lemma_weighted_sides, the whole equation as one nonlinear_arith assert, with
    the equations it follows from in `requires`: "Resource limit (rlimit) exceeded". How long that
    takes depends on the form: often under a minute, but with lemma_weighted_sides written out over
    the coordinates it can be many minutes. Do not wait for it. If a check takes more than about
    ten seconds, stop it and stage the step (R2).
  - In lemma_on_segment_witness, a vertical wall handled like a wall of length 0 (den = 1, t = 0,
    s = 0): "assertion failed" on is_common(…), with its y equation marked ✘.
*/
// BEGIN SPEC
fn segments_intersect(p1: Pt, p2: Pt, p3: Pt, p4: Pt) -> (r: bool)
    requires
        in_range(p1),
        in_range(p2),
        in_range(p3),
        in_range(p4),
    ensures
        r <==> common_point(p1, p2, p3, p4),
// END SPEC
{
    let r = (splits(p3, p4, p1, p2) && splits(p1, p2, p3, p4))
        || touches(p3, p4, p1) || touches(p3, p4, p2)
        || touches(p1, p2, p3) || touches(p1, p2, p4);
    proof {
        if common_point(p1, p2, p3, p4) {
            lemma_complete(p1, p2, p3, p4);
        } else if on_segment(p3, p4, p1) {
            lemma_on_segment_witness(p1, p2, p3, p4);
        } else if on_segment(p3, p4, p2) {
            lemma_on_segment_witness(p2, p1, p3, p4);
            lemma_symmetry(p2, p1, p3, p4);
        } else if on_segment(p1, p2, p3) {
            lemma_on_segment_witness(p3, p4, p1, p2);
            lemma_symmetry(p3, p4, p1, p2);
        } else if on_segment(p1, p2, p4) {
            lemma_on_segment_witness(p4, p3, p1, p2);
            lemma_symmetry(p4, p3, p1, p2);
            lemma_symmetry(p3, p4, p1, p2);
        } else if r {
            lemma_cramer(p1, p2, p3, p4);
        }
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write the five-way || first, with the two helper fns (R9), and do not touch the arithmetic: with
    the milestones still empty you can already prove segments_intersect from their ensures (each
    empty milestone reports its own error only). Then prove the milestones one at a time.
H2. Soundness: a symmetry lemma, common_point(p1, p2, p3, p4) ==> common_point(p2, p1, p3, p4) and
    common_point(p3, p4, p1, p2) (R6: t becomes den - t; t and s change places). Completeness: from
    den, t, s, the case t == 0 gives on_segment(p3, p4, p1), and t == den, s == 0, s == den follow by
    reversing and exchanging (R7). For 0 < t < den, lemma_weighted_sides gives opposite signs or both
    0 (R5). lemma_side_gap, used once per line, says that the two gaps are equal up to sign, so if
    one line's pair is 0, 0 the other line's pair is equal, and then 0 too.
    lemma_collinear_overlap: den times the common x lies between den * p1.x and den * p2.x and
    between den * p3.x and den * p4.x, so an endpoint of one x range is in the other range (R4). On a
    line that is not vertical, lemma_on_segment_witness's computation then puts y in its range. If
    all four x are equal, exchange the axes with a spec fn that swaps x and y (R7).
H3. lemma_cramer: u = p2 - p1, v = p4 - p3, c = p3 - p1 (coordinate by coordinate),
      d = ux * vy - uy * vx, t = cross(p3, p4, p1), s = -cross(p1, p2, p3);
      t * ux == d * cx + s * vx and t * uy == d * cy + s * vy (R2);
      d > 0: is_common(p1, p2, p3, p4, d, t, s); d < 0: is_common(p1, p2, p3, p4, -d, -t, -s) (R3).
    lemma_on_segment_witness, p3.x < p4.x: den = p4.x - p3.x, t = 0, s = p1.x - p3.x.
    lemma_weighted_sides: with x1 = p1.x - p3.x, x2 = p2.x - p3.x (likewise y1, y2),
      ex = (den - t) * x1 + t * x2 is s * vx, and ey is s * vy, so vx * ey == vy * ex (W2);
      then distribute vx and vy over the two terms of ey and ex (R2).
    lemma_collinear_overlap: m = den * p1.x + t * (p2.x - p1.x), then one nonlinear_arith assert
      with a || of four cases, whose requires are den > 0, the two brackets of m, and
      p1.x != p2.x || p3.x != p4.x. Each case says two things: an endpoint's x is in the other
      segment's x range, and that other segment's two x differ (p3.x != p4.x when p1 or p2 is in
      the range of p3 p4). Without the second part the assert still verifies, but the range may be
      a vertical segment's, and then the step from x to y has no den.
*/
