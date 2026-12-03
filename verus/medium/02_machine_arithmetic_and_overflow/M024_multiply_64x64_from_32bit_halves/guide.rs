/* Guide for M024 (64×64→128 multiply from 32-bit halves).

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
  - From a terminal: `tools/check-file verus/medium/02_machine_arithmetic_and_overflow/M024_multiply_64x64_from_32bit_halves/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M024` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no 64-bit words, no product
of two split words: a u32 times one 16-bit digit).
Assumed: Verus basics (fn, requires/ensures, u32/u64, `as int`, spec fn, proof fn); E083 (/ and %
by a literal power of two split a word exactly; a tight product bound); M021 (`assert … by
(nonlinear_arith) requires …`). R1 recalls the last one.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries work on u32 words split into two 16-bit digits, x == xh * 2^16 + xl with
// xh = x / 0x1_0000 and xl = x % 0x1_0000. A product of two digits fits in u32:
// (2^16 - 1)^2 = 0xFFFE_0001.

// ==== Part R ==================================================================================

// R1 · a proof fn whose body is `assert(F) by (nonlinear_arith) requires A, B;` changes the GOAL
// of its callers into its `requires`: the bound on a product of two digits is proved once, here,
// and each call only has to show that its two arguments are digits. Inside the body the fn's own
// `requires` are not visible to nonlinear_arith: list them again. The type range of a u32 alone
// (x < 2^32) bounds x * y only by (2^32 - 1)^2, which does not fit.
proof fn r1_digit_product(x: u32, y: u32)
    requires
        x < 0x1_0000,
        y < 0x1_0000,
    ensures
        x * y <= 0xFFFE_0001,
{
    // ? assert(x * y <= 0xFFFE_0001);
    // ? assert(x * y <= 0xFFFE_0001) by (nonlinear_arith);
    assert(x * y <= 0xFFFE_0001) by (nonlinear_arith) requires x < 0x1_0000, y < 0x1_0000;  // ◀ R1
}

// R2 · splitting with `/` and `%` by a literal, then calling R1 on the digits, changes the CONTEXT.
// After `wl = w % 0x1_0000` and `vh = v / 0x1_0000` the verifier knows w == (w / K) * K + wl and
// that both digits are < K (K = 0x1_0000) by itself, so R1's `requires` hold. The call adds R1's
// `ensures`, and with it the exec product `wl * vh` has no overflow goal left. `v >> 16` would
// give a digit with no known value.
fn r2_cross_product(w: u32, v: u32) -> (p: u32)
    ensures
        p == (w % 0x1_0000) * (v / 0x1_0000),
{
    let wl = w % 0x1_0000;
    let vh = v / 0x1_0000;
    // ? assert(w == w / 0x1_0000 * 0x1_0000 + wl);
    // ? assert(vh < 0x1_0000);
    // ? assert(v >> 16u32 == vh);
    proof { r1_digit_product(wl, vh); }  // ◀ R2
    wl * vh
}

// R3 · `assert(x * y == xh * y * K + xl * y) by (nonlinear_arith) requires x == xh * K + xl;`
// changes the CONTEXT: it multiplies out the product of a split number. Verus knows x == xh * K + xl
// (linear: a literal K), but does not distribute `* y` over it by itself. Afterwards the whole
// product x * y is a sum of partial products, each of which the code can compute. The parameters
// are u32: in the ensures and the step their products are ints already, so no `as int` is needed.
proof fn r3_expand(x: u32, y: u32, xh: u32, xl: u32)
    requires
        x == xh * 0x1_0000 + xl,
    ensures
        x * y == xh * y * 0x1_0000 + xl * y,
{
    // ? assert(x * y == xh * y * 0x1_0000 + xl * y);
    assert(x * y == xh * y * 0x1_0000 + xl * y) by (nonlinear_arith) requires x == xh * 0x1_0000 + xl;  // ◀ R3
}

// R4 · a column carry changes the GOAL: to add p1 * K to p0 as two u32 words, add column by
// column. The middle column holds the high digit of p0 and the low digit of p1; it fits easily
// (< 2 * K), its low digit goes into the low word, and its carry `mid / K` must go into the high
// word. Everything is `/` and `%` by a literal, which Verus does linearly: no step but the carry.
// Computing p1 * K + p0 in one u32 overflows.
fn r4_add_shifted(p0: u32, p1: u32) -> (r: (u32, u32))
    ensures
        r.0 * 0x1_0000_0000 + r.1 == p1 * 0x1_0000 + p0,
{
    let mut hi: u32 = p1 / 0x1_0000;
    let mid = p0 / 0x1_0000 + p1 % 0x1_0000;
    // ? let bad: u32 = p1 * 0x1_0000 + p0;
    hi = hi + mid / 0x1_0000;  // ◀ R4
    (hi, (mid % 0x1_0000) * 0x1_0000 + p0 % 0x1_0000)
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: a u32 times one 16-bit digit y, as two u32 words (the inner step of
// schoolbook multiplication). Split x into digits, bound both partial products (R1, R2), multiply
// out x * y (R3), and add the partial products column by column with one carry (R4).
fn w1_mul_by_digit(x: u32, y: u32) -> (r: (u32, u32))
    requires
        y < 0x1_0000,
    ensures
        r.0 * 0x1_0000_0000 + r.1 == x * y,
{
    let xl = x % 0x1_0000;
    let xh = x / 0x1_0000;
    proof { r1_digit_product(xl, y); }  // ◀ W1
    proof { r1_digit_product(xh, y); }  // ◀ W1
    let p0 = xl * y;
    let p1 = xh * y;
    proof { r3_expand(x, y, xh, xl); }  // ◀ W1
    let mut hi: u32 = p1 / 0x1_0000;
    let mid = p0 / 0x1_0000 + p1 % 0x1_0000;
    hi = hi + mid / 0x1_0000;  // ◀ W1
    (hi, (mid % 0x1_0000) * 0x1_0000 + p0 % 0x1_0000)
}

} // verus!
