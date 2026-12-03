/* Guide for M026 (Division by a constant via multiply and shift).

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
  - From a terminal: `tools/check-file verus/medium/02_machine_arithmetic_and_overflow/M026_division_by_constant_multiply_shift/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M026` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no magic multiplier, no ghost
divisor, no 32 + s shift: 16-bit shifts and fixed exponents instead).
Assumed: Verus basics (fn, requires/ensures, u16/u32/u64, `as int`, spec fn, proof fn); spec `/`
and `%` on int; E051 (lemma_u64_shr_is_div, lemma2_to64); E052 (lemma_pow2_adds); E030 and M021
(lemma_fundamental_div_mod); M019 and M021 (`assert … by (nonlinear_arith) requires …`); E083 (a
tight product bound before an exec `*`); E084 (Ghost parameters). R1, R2, R4 and R5 recall those.
*/
use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma_pow2_adds, lemma2_to64};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};
use vstd::bits::lemma_u64_shr_is_div;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries work on plain ints and machine words, with vstd's pow2(k) == 2^k.

// ==== Part R ==================================================================================

// R1 · `lemma2_to64();` and `lemma_pow2_adds(e1, e2);` change the CONTEXT. pow2 is defined through
// vstd's `pow`, which is opaque: Verus knows no value of pow2 by itself, not even pow2(16).
// lemma2_to64() gives the literal values pow2(0) … pow2(32) (and pow2(64)), nothing from 33 to
// 63; its companion lemma2_to64_rest() gives pow2(33) … pow2(64). Neither gives a value for a
// variable exponent such as pow2(16 + s): lemma_pow2_adds(e1, e2) gives
// pow2(e1 + e2) == pow2(e1) * pow2(e2), also for a variable exponent.
proof fn r1_pow2_split(s: nat)
    ensures
        pow2(16 + s) == 0x1_0000 * pow2(s),
{
    // ? assert(pow2(16) == 0x1_0000);
    lemma2_to64();  // ◀ R1
    // ? assert(pow2(40) == 0x100_0000_0000);
    // ? assert(pow2(40) == 0x100_0000_0000) by (compute);
    lemma_pow2_adds(16, s);  // ◀ R1
}

// R2 · `assert(F) by (nonlinear_arith) requires A, B;` changes the GOAL: F is proved from A and B
// alone, with reasoning about products. Here: a product of two bounded factors stays below a
// third product. The block sees nothing else: `t > 0` must be listed even though the fn's
// requires has it, and the value of a `let` is not seen either.
proof fn r2_product_below(y: int, e: int, t: int, n: int)
    requires
        0 <= y < 0x1_0000,
        0 <= e <= t,
        t > 0,
        n == 0x1_0000 * t,
    ensures
        y * e < n,
{
    // ? assert(y * e < n);
    // ? assert(y * e < n) by (nonlinear_arith) requires 0 <= y < 0x1_0000, 0 <= e <= t, n == 0x1_0000 * t;
    // ? let u = 0x1_0000 * t; assert(y * e < u) by (nonlinear_arith) requires 0 <= y < 0x1_0000, 0 <= e <= t, t > 0;
    assert(y * e < n) by (nonlinear_arith) requires 0 <= y < 0x1_0000, 0 <= e <= t, n == 0x1_0000 * t, t > 0;  // ◀ R2
}

// R3 · `lemma_fundamental_div_mod_converse(x, d, q, m);` (vstd, requires d != 0, 0 <= m < d and
// x == q * d + m) changes the CONTEXT: afterwards q == x / d and m == x % d. It is the way to
// show that a quotient IS some value: bound x between q * d and q * d + d, then call it. Its three
// requires are goals at the call.
proof fn r3_quotient_from_bounds(x: int, d: int, q: int)
    requires
        d > 0,
        q * d <= x < q * d + d,
    ensures
        x / d == q,
{
    // ? assert(x / d == q);
    // ? lemma_fundamental_div_mod_converse(x, d, q, x - q * d + 1);
    lemma_fundamental_div_mod_converse(x, d, q, x - q * d);  // ◀ R3
}

// R4 · a tight product bound before an exec `*` changes the GOAL LIST (E083): the overflow goal of
// `(x as u32) * c` is not proved from bounds on x and c, because Verus does not multiply bounds.
// nonlinear_arith knows a machine-typed variable's type range (x: u16 gives x <= 0xFFFF), but c
// is a u32 here, so its smaller bound from the requires must be listed.
fn r4_mul_u16(x: u16, c: u32) -> (p: u32)
    requires
        c <= 0xFFFF,
    ensures
        p == x * c,
{
    // ? assert(x * c <= 0xFFFF * 0xFFFF) by (nonlinear_arith);
    assert(x * c <= 0xFFFF * 0xFFFF) by (nonlinear_arith) requires c <= 0xFFFF;  // ◀ R4
    (x as u32) * c
}

// R5 · `lemma_u64_shr_is_div(p, k);` (vstd::bits, requires k < 64) changes the CONTEXT: afterwards
// p >> k == p / pow2(k) is known. Exec `>>` has no arithmetic meaning by itself, and for a
// VARIABLE shift k a `by (bit_vector)` assert cannot help either, since it cannot mention pow2.
fn r5_shift_right(p: u64, k: u64) -> (r: u64)
    requires
        k < 64,
    ensures
        r == p as nat / pow2(k as nat),
{
    // ? assert(p >> 1 == p / 2);
    // ? proof { lemma_u64_shr_is_div(p, 64); }
    proof {
        lemma_u64_shr_is_div(p, k);  // ◀ R5
    }
    p >> k
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: scaling both sides of a division by k > 0 keeps the quotient. Split x by d
// (lemma_fundamental_div_mod), bound x * k - q * (d * k) into [0, d * k) with one nonlinear step,
// then the converse names the quotient.
proof fn w1_scale(x: int, d: int, k: int)
    requires
        x >= 0,
        d > 0,
        k > 0,
    ensures
        (x * k) / (d * k) == x / d,
{
    let q = x / d;
    let m = x % d;
    lemma_fundamental_div_mod(x, d);
    assert(0 <= x * k - q * (d * k) < d * k) by (nonlinear_arith) requires x == d * q + m, 0 <= m < d, k > 0;  // ◀ W1
    lemma_fundamental_div_mod_converse(x * k, d * k, q, x * k - q * (d * k));  // ◀ W1
}

// W2 · R1 + R4 + R5: scale a u32 by a 16-bit fraction c / 2^16 (Q16 fixed point), rounding down:
// bound the product (R4), shift by 16 (R5), and name pow2(16) (R1).
fn w2_scale_q16(x: u32, c: u32) -> (r: u64)
    requires
        c <= 0x1_0000,
    ensures
        r == (x as int) * (c as int) / 0x1_0000,
{
    assert(x * c <= 0xFFFF_FFFF * 0x1_0000) by (nonlinear_arith) requires c <= 0x1_0000;  // ◀ W2
    let p = (x as u64) * (c as u64);
    proof {
        lemma_u64_shr_is_div(p, 16);  // ◀ W2
        lemma2_to64();  // ◀ W2
    }
    p >> 16
}

// W3 · R1 twice: a power of two above 2^32 as a literal. lemma2_to64() gives nothing from pow2(33)
// to pow2(63), so split the exponent at 32 first. (vstd's lemma2_to64_rest() lists pow2(33) …
// pow2(64) too; the split is the move that also works for a variable exponent, as in R1.)
proof fn w3_beyond_32()
    ensures
        pow2(40) == 0x100_0000_0000,
{
    lemma2_to64();  // ◀ W3
    lemma_pow2_adds(32, 8);  // ◀ W3
}

} // verus!
