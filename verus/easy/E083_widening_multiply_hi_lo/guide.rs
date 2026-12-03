/* Guide for E083 (Widening multiply into high and low words).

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
  - From a terminal: `tools/check-file verus/easy/E083_widening_multiply_hi_lo/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E083` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no 64-bit words, no pairs).
Assumed: Verus basics (fn, requires/ensures, u32/u64, assert), and E046 (Wide product): widening
casts `as u128` and `assert(F) by (nonlinear_arith)` to bound a product before computing it.
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · a TIGHT product bound changes the GOAL LIST: every exec `+` after the multiplication is an
// overflow goal too, so the bound on a * b must leave room for what is added. The type's maximum
// (E046's `a * b <= u64::MAX` here) covers the `*` only. The largest product of two u32 is
// u32::MAX * u32::MAX = 2^64 - 2^33 + 1, which leaves 2^33 - 2: room for two more u32.
fn r1_mul_add(a: u32, b: u32, c: u32) -> (r: u64)
    ensures
        r == a * b + c,
{
    assert(a * b <= u64::MAX) by (nonlinear_arith);  // E046's bound: enough for the `*` alone
    // ? assert(a * b + c <= u64::MAX);
    assert(a * b <= u32::MAX * u32::MAX) by (nonlinear_arith);  // ◀ R1
    (a as u64) * (b as u64) + (c as u64)
}

// R2 · `/` and `%` by a literal power of two, then a narrowing cast, change the CONTEXT. For a
// literal K the verifier knows x == (x / K) * K + x % K and 0 <= x % K < K. A narrowing cast
// `y as u16` keeps the value of y only when the verifier can show y fits in u16; otherwise its
// value is unknown. Shifts are no better: `x >> 16` has no arithmetic meaning by itself, and
// `x as u16` (truncation) has an unknown value.
fn r2_split(x: u64) -> (r: (u16, u16))
    requires
        x < 0x1_0000_0000,  // ◀ R2
    ensures
        r.0 * 0x1_0000 + r.1 == x,
{
    // ? assert(x == x / 0x1_0000 * 0x1_0000 + x % 0x1_0000);
    // ? assert((x / 0x1_0000) as u16 == x / 0x1_0000);
    // ? assert(x >> 16 == x / 0x1_0000);
    // ? assert(x as u16 == x % 0x1_0000);
    ((x / 0x1_0000) as u16, (x % 0x1_0000) as u16)
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: the high half of a 32 x 32-bit product (an x86 MUL / RISC-V MULHU on one word).
//   Bound the product (R1; nothing is added, so the bound only has to cover the `*`), compute it
//   in u64, divide by the literal 2^32 and cast down: the quotient fits in u32 (R2).
fn w1_mul_high(a: u32, b: u32) -> (h: u32)
    ensures
        h == a * b / 0x1_0000_0000,
{
    assert(a * b <= u32::MAX * u32::MAX) by (nonlinear_arith);  // ◀ W1
    ((a as u64) * (b as u64) / 0x1_0000_0000) as u32
}

} // verus!
