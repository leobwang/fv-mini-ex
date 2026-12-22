/* Guide for E147 (Orientation test in i64 without overflow).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E147_orientation_without_overflow/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E147` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a dot product: is a target
ahead of the robot or behind it?).
Assumed: Verus basics (fn, requires/ensures, let, if, early return, i32/i64, enum, spec fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Motion: which way a wheel turns. Side: where a target lies relative to the robot's heading.
pub enum Motion {
    Forward,
    Backward,
    Stopped,
}

pub enum Side {
    Ahead,
    Behind,
    Abeam,  // exactly sideways
}

// dot(h, t) = hx * tx + hy * ty for the heading vector h = (hx, hy) and the vector t = (tx, ty)
// from the robot to the target: positive when the target is ahead, negative when it is behind.
pub open spec fn dot(hx: int, hy: int, tx: int, ty: int) -> int {
    hx * tx + hy * ty
}

// ==== Part R ==================================================================================

// R1 · the widening cast `x as i64` of an i32 changes the GOAL. Exec `x - y` must fit the type it
// is computed in. In i32 the difference of two arbitrary values may not fit; the cast keeps the
// value, negative ones included, and in i64 every such difference fits. Casting the result,
// `(x - y) as i64`, is too late: the i32 subtraction comes first. (The final `as i64` does
// nothing once x and y are i64; it lets the line compile with the step commented out.)
fn r1_gap(x: i32, y: i32) -> (d: i64)
    ensures
        d == x - y,
{
    // ? assert((-5i32) as i64 == -5);
    let (x, y) = (x as i64, y as i64);  // ◀ R1
    // ? assert(-0x1_0000_0000 < x - y < 0x1_0000_0000);
    (x - y) as i64
}

// R2 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL: F is proved by a separate
// prover that reasons about products of variables, which the default solver does not do. It sees
// ONLY its own `requires` A and the types of the variables. For SIGNED factors both ends count:
// two very negative factors have a huge positive product, so A gives a lower and an upper bound
// for each factor, and F bounds the product on both sides (exec `f * v` has an overflow goal at
// each end of i64). Here: power = force * speed, negative when the motor brakes.
fn r2_power(f: i64, v: i64) -> (p: i64)
    requires
        -1_000_000 <= f <= 1_000_000,
        -1_000_000 <= v <= 1_000_000,
    ensures
        p == f * v,
{
    // ? assert(-1_000_000_000_000 <= f * v <= 1_000_000_000_000);
    // ? assert(f * v <= 1_000_000_000_000) by (nonlinear_arith) requires f <= 1_000_000, v <= 1_000_000;
    assert(-1_000_000_000_000 <= f * v <= 1_000_000_000_000) by (nonlinear_arith) requires -1_000_000 <= f <= 1_000_000, -1_000_000 <= v <= 1_000_000;  // ◀ R2
    f * v
}

// R3 · `ensures r is A <==> P, r is B <==> Q` on an enum result changes the GOAL LIST: every
// return proves every clause, for the variant it returns. Returning A needs P and !Q; returning
// the third variant needs !P and !Q. So each return sits behind the test that supplies its facts.
fn r3_motion(v: i64) -> (m: Motion)
    ensures
        m is Forward <==> v > 0,
        m is Backward <==> v < 0,
{
    // ? return Motion::Stopped;
    if v > 0 {
        return Motion::Forward;
    }
    if v < 0 {
        return Motion::Backward;  // ◀ R3
    }
    // ? assert(v == 0);
    Motion::Stopped
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: is the target ahead or behind? The sign of a sum of two products decides.
// Widen (R1), bound each product on its own (R2), and only then add: from the two bounds the
// solver gets the range of the sum by itself, since a sum is linear. Then test the sign (R3).
fn w1_side(hx: i32, hy: i32, tx: i32, ty: i32) -> (s: Side)
    requires
        -1_000_000_000 <= hx <= 1_000_000_000,
        -1_000_000_000 <= hy <= 1_000_000_000,
        -1_000_000_000 <= tx <= 1_000_000_000,
        -1_000_000_000 <= ty <= 1_000_000_000,
    ensures
        s is Ahead <==> dot(hx as int, hy as int, tx as int, ty as int) > 0,
        s is Behind <==> dot(hx as int, hy as int, tx as int, ty as int) < 0,
{
    let (p, q, r, s) = (hx as i64, tx as i64, hy as i64, ty as i64);
    assert(-1_000_000_000_000_000_000 <= p * q <= 1_000_000_000_000_000_000) by (nonlinear_arith) requires -1_000_000_000 <= p <= 1_000_000_000, -1_000_000_000 <= q <= 1_000_000_000;  // ◀ W1
    assert(-1_000_000_000_000_000_000 <= r * s <= 1_000_000_000_000_000_000) by (nonlinear_arith) requires -1_000_000_000 <= r <= 1_000_000_000, -1_000_000_000 <= s <= 1_000_000_000;  // ◀ W1
    // ? assert(-2_000_000_000_000_000_000 <= p * q + r * s <= 2_000_000_000_000_000_000);
    let d = p * q + r * s;
    if d > 0 {
        Side::Ahead
    } else if d < 0 {
        Side::Behind
    } else {
        Side::Abeam
    }
}

} // verus!
