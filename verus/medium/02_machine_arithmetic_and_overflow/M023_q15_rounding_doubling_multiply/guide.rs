/* Guide for M023 (Q15 rounding doubling multiply-high (SQRDMULH)).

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
  - From a terminal: `tools/check-file verus/medium/02_machine_arithmetic_and_overflow/M023_q15_rounding_doubling_multiply/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M023` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (8-bit lanes,
16-bit intermediates).
Part W: entries combined, on objects that are not the exercise's (no rounding constant, no
32-bit intermediate).
Assumed: Verus basics (fn, requires/ensures, i8/i16/i32, `as int`, spec fn, proof fn); E029 and
E050 (`assert … by (bit_vector) requires …`); E016 (`assert … by (nonlinear_arith)`). R2 and R3
recall those two.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------

// x clamped to the i8 range [-128, 127].
spec fn clip8(v: int) -> int {
    if v < -0x80 { -0x80 } else if v > 0x7F { 0x7F } else { v }
}

// ==== Part R ==================================================================================

// R1 · `if c { return e; }` (an early return) changes the CONTEXT: after the `if`, `!c` is known.
// One input whose result does not fit gets its own answer first; the code after it may then
// assume that input is excluded. Here -x overflows i8 for x == -128 only (-(-128) = 128 > 127).
fn r1_negate_saturating(x: i8) -> (r: i8)
    ensures
        r == clip8(-x),
{
    if x == -0x80 { return 0x7F; }  // ◀ R1
    // ? assert(x > -0x80);
    -x
}

// R2 · `assert(lo <= x * y <= hi) by (nonlinear_arith) requires A;` changes the GOAL: a bound on a
// product of two variables, which Verus does not get from bounds on each factor. The block sees
// only A and the type ranges of x and y (i8 here), so a fact that excludes an input (from R1, or
// from `requires`) must be listed. The bound must be tight: 128 * 128 = 0x4000 leaves 2 * p
// overflowing i16; excluding x == y == -128 gives 128 * 127 = 0x3F80.
fn r2_double_product(x: i8, y: i8) -> (r: i16)
    requires
        !(x == -0x80 && y == -0x80),
    ensures
        r == 2 * (x * y),
{
    // ? assert(x * y <= 0x3F80) by (nonlinear_arith);
    assert(-0x3F80 <= x * y <= 0x3F80) by (nonlinear_arith) requires !(x == -0x80 && y == -0x80);  // ◀ R2
    let p = (x as i16) * (y as i16);
    2 * p
}

// R3 · `assert(r * K <= t < r * K + K) by (bit_vector) requires r == t >> s;` (K = 2^s) changes the
// CONTEXT: an arithmetic shift right `>>` on a signed integer is floor division by 2^s, but Verus
// knows nothing about `>>` outside bit_vector. The bracket says r is that floor, in a form the
// ordinary solver can use: with it, r == t / K (spec `/`, floor) follows by linear reasoning.
// Exec `t / K` on a signed type truncates toward zero instead: -1 / 256 is 0 in exec code, -1 in spec.
fn r3_floor_shift(t: i16) -> (r: i16)
    ensures
        r == t / 0x100,
{
    let r = t >> 8;
    // ? assert(r == t / 0x100);
    // ? assert(r * 0x100 <= t) by (bit_vector);
    assert(r * 0x100 <= t < r * 0x100 + 0x100) by (bit_vector) requires r == t >> 8i16;  // ◀ R3
    // ? let q = t / 0x100; assert(q == r);
    r
}

// R4 · `assert(3 * x * y == 3 * (x * y)) by (nonlinear_arith);` changes the CONTEXT: `3 * x * y`
// is `(3 * x) * y`, and Verus does not regroup a product by itself. Exec code computes the inner
// product first (`p = x * y`, then `3 * p`), so a spec written as `3 * x * y` needs this identity.
proof fn r4_regroup(x: int, y: int, z: int)
    requires
        z == x * y,
    ensures
        3 * x * y == 3 * z,
{
    // ? assert(3 * x * y == 3 * (x * y));
    assert(3 * x * y == 3 * (x * y)) by (nonlinear_arith);  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: the high half of a Q7 product, rounded down (no doubling, no rounding constant,
// no saturation: the one input that would overflow is excluded by `requires`). The product fits
// i16 (R2), the shift is a floor division (R3), and the narrowing cast `r as i8` is exact once
// the bracket bounds r.
fn w1_mul_high_q7(x: i8, y: i8) -> (r: i8)
    requires
        !(x == -0x80 && y == -0x80),
    ensures
        r == (x * y) / 0x80,
{
    assert(-0x3F80 <= x * y <= 0x3F80) by (nonlinear_arith) requires !(x == -0x80 && y == -0x80);  // ◀ W1
    let p = (x as i16) * (y as i16);
    let r = p >> 7;
    // ? assert(-0x80 <= r <= 0x7F);
    assert(r * 0x80 <= p < r * 0x80 + 0x80) by (bit_vector) requires r == p >> 7i16;  // ◀ W1
    r as i8
}

// W2 · R1 + R2 + R4: the doubled product of two i8 lanes into i16, saturated (ARM SQDMULL on one
// 8-bit lane: no high half, no rounding). Only x == y == -128 saturates: 2 * 128 * 128 = 0x8000.
fn w2_saturating_doubled_product(x: i8, y: i8) -> (r: i16)
    ensures
        r == (if 2 * x * y > 0x7FFF { 0x7FFF } else { 2 * x * y }),
{
    if x == -0x80 && y == -0x80 { return 0x7FFF; }
    assert(-0x3F80 <= x * y <= 0x3F80) by (nonlinear_arith) requires !(x == -0x80 && y == -0x80);  // ◀ W2
    let p = (x as i16) * (y as i16);
    assert(2 * x * y == 2 * (x * y)) by (nonlinear_arith);  // ◀ W2
    2 * p
}

} // verus!
