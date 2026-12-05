/* Guide for M204 (Tag, index, offset round trip).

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
  - From a terminal: `tools/check-file verus/medium/17_memory_hierarchy/M204_tag_index_offset_round_trip/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M204` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no tag, index or offset).
Assumed: Verus basics (fn, proof fn, requires/ensures, assert, proof { } blocks in exec code),
u64 and the spec types nat/int, `x as nat`, tuples. E051 (Shift is division) met
lemma_u64_shr_is_div and pow2.
*/
use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma_pow2_pos, lemma_pow2_adds};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_breakdown};
use vstd::bits::{low_bits_mask, lemma_u64_pow2_no_overflow, lemma_u64_shl_is_mul, lemma_u64_shr_is_div, lemma_u64_low_bits_mask_is_mod};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// base(x, e) = x rounded down to a multiple of 2^e: the first byte of the 2^e-byte block that
// holds byte x.
pub open spec fn base(x: nat, e: nat) -> nat {
    (x / pow2(e)) * pow2(e)
}

// ==== Part R ==================================================================================

// R1 · `lemma_u64_shr_is_div(x, s);` changes the CONTEXT: afterwards x >> s == x as nat /
// pow2(s as nat). Its `requires s < 64` is a GOAL at the call. The shift s is a u64: a computed
// shift such as j + k is an int in proof code, so pass `(j + k) as u64`.
fn r1_shr(x: u64, j: u64, k: u64) -> (r: u64)
    requires
        j + k < 64,
    ensures
        r == x as nat / pow2((j + k) as nat),
{
    proof {
        lemma_u64_shr_is_div(x, (j + k) as u64);  // ◀ R1
    }
    x >> (j + k)
}

// R2 · `1u64 << n` is pow2(n), from two vstd lemmas IN THIS ORDER. lemma_u64_shl_is_mul(x, s)
// changes the CONTEXT (x << s == x * pow2(s)), but its `requires x * pow2(s) <= u64::MAX` is a
// GOAL at the call. lemma_u64_pow2_no_overflow(n) changes the CONTEXT first: 0 < pow2(n) <
// u64::MAX, which is that requires for x = 1.
fn r2_pow(n: u64) -> (p: u64)
    requires
        n < 64,
    ensures
        p == pow2(n as nat),
        p >= 1,
{
    proof {
        // ? assert(1u64 << n == pow2(n as nat));
        lemma_u64_pow2_no_overflow(n as nat);  // ◀ R2
        lemma_u64_shl_is_mul(1u64, n);  // ◀ R2
    }
    1u64 << n
}

// R3 · `lemma_u64_low_bits_mask_is_mod(x, n);` changes the CONTEXT: x & (low_bits_mask(n) as u64)
// == x % (pow2(n) as u64). low_bits_mask(n) is vstd's spec fn for 2^n - 1 (n one-bits). Both
// sides carry an `as u64` cast, which is exact only once pow2(n) is known to fit in a u64: that is
// lemma_u64_pow2_no_overflow(n) again.
fn r3_low(x: u64, m: u64, n: u64) -> (r: u64)
    requires
        n < 64,
        m == low_bits_mask(n as nat),
    ensures
        r == x as nat % pow2(n as nat),
{
    proof {
        lemma_u64_low_bits_mask_is_mod(x, n as nat);  // ◀ R3
        lemma_u64_pow2_no_overflow(n as nat);  // ◀ R3
    }
    x & m
}

// R4 · power-of-two facts change the CONTEXT. vstd defines pow2 through an opaque pow, so even
// pow2(e) > 0 is unknown until `lemma_pow2_pos(e)`. `lemma_pow2_adds(e1, e2)` gives
// pow2(e1 + e2) == pow2(e1) * pow2(e2): one division by 2^(e1+e2) becomes a division by a product.
proof fn r4_pow2(x: nat, e1: nat, e2: nat)
    ensures
        x % pow2(e1 + e2) < pow2(e1) * pow2(e2),
{
    lemma_pow2_pos(e1 + e2);  // ◀ R4
    lemma_pow2_adds(e1, e2);  // ◀ R4
}

// R5 · two division equations for a VARIABLE divisor change the CONTEXT. For a literal divisor the
// verifier knows them by itself; for d it knows only 0 <= x % d < d.
//   lemma_fundamental_div_mod(x, d)   (d != 0):        x == d * (x / d) + x % d
//   lemma_breakdown(x, y, z)          (y > 0, z > 0):  x % (y * z) == y * ((x / y) % z) + x % y
// The second cuts the low part of x (below y * z) once more, at y.
proof fn r5_div_mod(x: nat, y: nat, z: nat)
    requires
        y > 0,
        z > 0,
    ensures
        x - x % y == y * (x / y),
        x % (y * z) - x % y == y * ((x / y) % z),
{
    lemma_fundamental_div_mod(x as int, y as int);  // ◀ R5
    lemma_breakdown(x as int, y as int, z as int);  // ◀ R5
}

// R6 · `assert(d * q == q * d) by (nonlinear_arith);` changes the CONTEXT. A lemma's equation names
// its products in the lemma's order (pow2(e) * (x / pow2(e))). A goal that writes the product the
// other way round ((x / pow2(e)) * pow2(e), here inside base) is not matched to it: state the swap.
// A plain assert of the swap verifies here, but whether it does depends on the rest of the file
// (cheatsheet R6 has a measured failure); `by (nonlinear_arith)` (R7) is the robust form.
proof fn r6_swap(x: nat, e: nat)
    ensures
        base(x, e) + x % pow2(e) == x,
{
    lemma_pow2_pos(e);
    lemma_fundamental_div_mod(x as int, pow2(e) as int);
    assert(pow2(e) * (x / pow2(e)) == (x / pow2(e)) * pow2(e)) by (nonlinear_arith);  // ◀ R6
}

// R7 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL: F is proved from A alone
// (not from the function's requires), with products of variables allowed. The verifier does no
// such reasoning by itself: from i < h it does not get i * w < h * w, and it does not regroup
// t * (w * h) as (t * h) * w.
proof fn r7_nonlinear(i: nat, j: nat, t: nat, w: nat, h: nat)
    requires
        i < h,
        j < w,
    ensures
        i * w + j < w * h,
        t * (w * h) == (t * h) * w,
{
    // ? assert(i * w < h * w);
    assert(i * w + j < w * h) by (nonlinear_arith) requires i < h, j < w;  // ◀ R7
    assert(t * (w * h) == (t * h) * w) by (nonlinear_arith);  // ◀ R7
}

// R8 · `lemma_fundamental_div_mod_converse(x, d, q, r);` changes the CONTEXT: quotient and
// remainder are unique. If x == q * d + r and 0 <= r < d (its requires, GOALS at the call), then
// q == x / d and r == x % d.
proof fn r8_unique(q: nat, r: nat, d: nat)
    requires
        r < d,
    ensures
        (q * d + r) / d == q,
        (q * d + r) % d == r,
{
    lemma_fundamental_div_mod_converse((q * d + r) as int, d as int, q as int, r as int);  // ◀ R8
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R4 + R5: the block base of byte x, computed as (x >> n) << n (clear the low n
// bits). The shift right is a division (R1). The shift left is a product (R2's lemma), whose
// requires (x / 2^n) * 2^n <= u64::MAX comes from x == 2^n * (x / 2^n) + x % 2^n (R4, R5).
fn w1_align_down(x: u64, n: u64) -> (r: u64)
    requires
        n < 64,
    ensures
        r == base(x as nat, n as nat),
        r <= x,
{
    let q = x >> n;
    proof {
        lemma_u64_shr_is_div(x, n);  // ◀ W1
        lemma_pow2_pos(n as nat);  // ◀ W1
        lemma_fundamental_div_mod(x as int, pow2(n as nat) as int);  // ◀ W1
        lemma_u64_shl_is_mul(q, n);  // ◀ W1
    }
    q << n
}

// W2 · R7 + R8: a framebuffer of h rows of w pixels stores pixel (row, col) at i = row * w + col.
// i fits in the buffer (R7), and dividing i by w gives back the row and the column (R8).
proof fn w2_pixel(row: nat, col: nat, w: nat, h: nat)
    requires
        row < h,
        col < w,
    ensures
        row * w + col < w * h,
        (row * w + col) / w == row,
        (row * w + col) % w == col,
{
    assert(row * w + col < w * h) by (nonlinear_arith) requires row < h, col < w;  // ◀ W2
    lemma_fundamental_div_mod_converse((row * w + col) as int, w as int, row as int, col as int);  // ◀ W2
}

} // verus!
