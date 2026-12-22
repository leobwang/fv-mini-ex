// E148 | Orientation test in i64 without overflow | 2-3 min | i32 -> i64 widening, by (nonlinear_arith), two-sided product bounds, enum result
// GOAL
//   Standing at point o and facing point a, is point b on the left (Ccw, a counterclockwise turn),
//   on the right (Cw, clockwise), or on the line through o and a (Collinear)? This is the
//   primitive behind geofences and segment intersection (CGAL's orientation_2, Box2D's b2Cross).
//   A point is a Pt: i32 coordinates x (to the right) and y (up) in mm, each within
//   +-(2^30 - 1). The answer is the sign of the cross product of the vectors o->a and o->b,
//     cross(o, a, b) = (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x),
//   an exact integer in the spec: Ccw when it is positive, Cw when negative, Collinear when 0.
//   Compute it in i64: the range of the coordinates makes that possible, so i128 is banned.
// BANNED: i128
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · orient
  1. Compute the four coordinate differences (x and y of o->a, x and y of o->b) as i64 values,
     widening before the multiplication. Each is strictly between -2^31 and 2^31.             R1
  2. Before multiplying, bound each of the two products: one `assert(...) by (nonlinear_arith)
     requires ...;` per product, strictly between -2^62 and 2^62. Its `requires` restates both
     ends of the range of both factors.                                                       R2
  3. Subtract the products. With both bounds known, the result is strictly between -2^63 and
     2^63 by linear reasoning, so this step needs no help.                                    W1
  4. Branch on the sign of the result and return the matching variant.                        R3
  Checkpoints (try them on a copy, with `tools/check-file <copy>`). Differences and products left
  in i32: "possible arithmetic underflow/overflow" on both products, `ux * vy < 2147483648`
  marked ✘ (ux, vy: your names for two differences). Step 2 left out: the same error on both
  products, now with `ux * vy < 9223372036854775808` (2^63) marked ✘. Only one product bounded:
  the same error on the other product, and on the subtraction. Asserts without their `requires`,
  or with upper bounds only: "assertion failed". The Cw branch left out: "postcondition not
  satisfied" on `r is Cw <==> …`.
*/
// BEGIN SPEC
#[derive(Clone, Copy)]
struct Pt {
    x: i32,
    y: i32,
}

#[derive(Clone, Copy)]
enum Orient {
    Ccw,
    Cw,
    Collinear,
}

// |p.x| and |p.y| are at most 2^30 - 1
spec fn in_range(p: Pt) -> bool {
    -0x3FFF_FFFF <= p.x <= 0x3FFF_FFFF && -0x3FFF_FFFF <= p.y <= 0x3FFF_FFFF
}

spec fn cross(o: Pt, a: Pt, b: Pt) -> int {
    (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x)
}

fn orient(o: Pt, a: Pt, b: Pt) -> (r: Orient)
    requires
        in_range(o),
        in_range(a),
        in_range(b),
    ensures
        r is Ccw <==> cross(o, a, b) > 0,
        r is Cw <==> cross(o, a, b) < 0,
// END SPEC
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

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The formula is given; the work is convincing Verus that no step of it overflows. Widen to i64
    first (R1). The differences are then fine, but the two products are not proved to fit (R2).
H2. Each difference is strictly within +-2^31, so each product is strictly within +-2^62, and a
    difference of two such products fits i64. State the product bounds with by (nonlinear_arith),
    one per product, with both ends of both factors in `requires` (R2, W1). Then test the sign (R3).
H3. let ux = a.x as i64 - o.x as i64;  (likewise uy; vx, vy from b)
    assert(-0x4000_0000_0000_0000 < ux * vy < 0x4000_0000_0000_0000) by (nonlinear_arith)
        requires -0x8000_0000 < ux < 0x8000_0000, -0x8000_0000 < vy < 0x8000_0000;
    and the same for uy * vx.
*/
