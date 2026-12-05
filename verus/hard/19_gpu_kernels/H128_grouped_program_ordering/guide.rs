/* Guide for H128 (Grouped program ordering is a bijection).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or a lemma call fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/19_gpu_kernels/H128_grouped_program_ordering/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H128` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (framebuffer pixels and frames,
not programs and tiles).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, int), spec `/` and `%` on int, the
vstd division lemmas and exists witnesses of M229, `by (nonlinear_arith) requires` of M233.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};
use vstd::arithmetic::mul::{lemma_mul_is_commutative};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A framebuffer w pixels wide, stored row by row: pixel (r, c) sits at offset pix(r, c, w), and
// offset k holds the pixel in row row_of(k, w), column col_of(k, w). mn(a, b) is the smaller of
// a and b, written as an `if`.
pub open spec fn pix(r: int, c: int, w: int) -> int {
    r * w + c
}

pub open spec fn row_of(k: int, w: int) -> int {
    k / w
}

pub open spec fn col_of(k: int, w: int) -> int {
    k % w
}

pub open spec fn mn(a: int, b: int) -> int {
    if a < b { a } else { b }
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (nonlinear_arith) requires A, B;` adds A and B to the GOAL LIST (each must be
// known at that point), then proves F from A and B ALONE, with products of unknowns allowed;
// afterwards F is in the CONTEXT. The function's requires and earlier facts are not visible inside,
// so a bare `by (nonlinear_arith)` does not see w >= 1 and h >= 1.
proof fn r1_nonlinear(w: int, h: int)
    requires
        w >= 1,
        h >= 1,
    ensures
        h * w >= 1,
{
    // ? assert(h * w >= 1);
    // ? assert(h * w >= 1) by (nonlinear_arith);
    assert(h * w >= 1) by (nonlinear_arith) requires w >= 1, h >= 1;  // ◀ R1
}

// R2 · a `let` name is opaque inside a nonlinear assert: `let n = h * w;` binds n, but the
// nonlinear solver sees only its own requires, and n == h * w is not among them unless you write
// it. Restating the definition in the requires changes the CONTEXT inside the assert.
proof fn r2_let(w: int, h: int)
    requires
        w >= 1,
        h >= 1,
    ensures
        h * w >= 1,
{
    let n = h * w;
    // ? assert(n >= 1) by (nonlinear_arith) requires w >= 1, h >= 1;
    assert(n >= 1) by (nonlinear_arith) requires w >= 1, h >= 1, n == h * w;  // ◀ R2
}

// R3 · products of three unknowns: the verifier does not regroup them. Frame f of a stack of
// frames, each h rows of w pixels, starts at f * (h * w); it is also the start of row f * h, at
// (f * h) * w. A nonlinear assert proves the regrouping and puts it in the CONTEXT.
proof fn r3_regroup(f: int, h: int, w: int)
    ensures
        f * (h * w) == (f * h) * w,
{
    // ? assert(f * (h * w) == (f * h) * w);
    assert(f * (h * w) == (f * h) * w) by (nonlinear_arith);  // ◀ R3
}

// R4 · `lemma_fundamental_div_mod(k, d);` requires d != 0, a GOAL at the call. When d is a
// product (h * w), that goal is a product fact, so prove the product positive first (R1).
// Afterwards the CONTEXT has k == d * (k / d) + k % d.
proof fn r4_product_divisor(k: int, h: int, w: int)
    requires
        w >= 1,
        h >= 1,
    ensures
        k == (h * w) * (k / (h * w)) + k % (h * w),
{
    assert(h * w >= 1) by (nonlinear_arith) requires w >= 1, h >= 1;  // ◀ R4
    lemma_fundamental_div_mod(k, h * w);  // ◀ R4
}

// R5 · `lemma_mul_is_commutative(x, y);` changes the CONTEXT: x * y == y * x. The verifier splits
// the `if` inside mn by itself, but it matches products only in the order written: from
// x < a * n and x < b * n it knows x < mn(a, b) * n (probe) and not x < n * mn(a, b).
proof fn r5_order(x: int, a: int, b: int, n: int)
    requires
        x < a * n,
        x < b * n,
    ensures
        x < n * mn(a, b),
{
    // ? assert(x < mn(a, b) * n);
    lemma_mul_is_commutative(n, mn(a, b));  // ◀ R5
}

// R6 · `lemma_fundamental_div_mod_converse(x, d, q, r);` adds its requires to the GOAL LIST
// (d != 0, 0 <= r < d, x == q * d + r), then changes the CONTEXT: q == x / d and r == x % d.
// Its requires writes the product q * d, the quotient first: pix's order. Written d * q + r the
// requires is not matched (probe).
proof fn r6_converse(r: int, c: int, w: int)
    requires
        w >= 1,
        0 <= c < w,
    ensures
        row_of(pix(r, c, w), w) == r,
        col_of(pix(r, c, w), w) == c,
{
    // ? lemma_fundamental_div_mod_converse(w * r + c, w, r, c);
    lemma_fundamental_div_mod_converse(pix(r, c, w), w, r, c);  // ◀ R6
}

// R7 · a lemma call whose ensures mentions the trigger term at a witness also proves the exists.
// The goal `exists|k| … #[trigger] row_of(k, w) …` needs the term row_of(…, w) at some k in the
// CONTEXT. R6's ensures writes row_of(pix(r, c, w), w): calling it supplies the witness
// pix(r, c, w) and the facts about it, with no separate assert.
proof fn r7_witness(r: int, c: int, w: int)
    requires
        w >= 1,
        0 <= c < w,
    ensures
        exists|k: int| #[trigger] row_of(k, w) == r && col_of(k, w) == c,
{
    // ? assert(exists|k: int| row_of(k, w) == r && col_of(k, w) == c);
    r6_converse(r, c, w);  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R2 + R4 + R1: a stack of nf frames, each n = h * w pixels; offset k < nf * n lies in frame
// k / n < nf. n is a product, so first n >= 1 (R1), with n's definition in the requires since n
// is a let (R2); then the identity at the divisor n (R4); then one nonlinear step that gets, in
// its requires, the identity and the bounds it needs (R1). Only the last line is a step here:
// without either earlier line the last assert's own requires fail (cheatsheet, Traps).
proof fn w1_frame_in_range(k: int, nf: int, h: int, w: int)
    requires
        w >= 1,
        h >= 1,
        k < nf * (h * w),
    ensures
        k / (h * w) < nf,
{
    let n = h * w;
    assert(n >= 1) by (nonlinear_arith) requires w >= 1, h >= 1, n == h * w;
    lemma_fundamental_div_mod(k, n);
    // ? assert(k / n < nf);
    assert(k / n < nf) by (nonlinear_arith) requires n >= 1, k == n * (k / n) + k % n, 0 <= k % n, k < nf * n;  // ◀ W1
}

// W2 · R4 + R5: the left inverse of the row-major layout: the pixel at offset k's row and column
// is offset k again. The identity gives w * (k / w); pix writes (k / w) * w, so turn it round.
proof fn w2_left_inverse(k: int, w: int)
    requires
        w >= 1,
    ensures
        pix(row_of(k, w), col_of(k, w), w) == k,
{
    lemma_fundamental_div_mod(k, w);  // ◀ W2
    lemma_mul_is_commutative(w, k / w);  // ◀ W2
}

// W3 · W2 twice: injectivity from a left inverse. If two offsets have the same row and column,
// each is pix of that row and column (W2), so they are equal. The verifier does the last step
// itself: equal arguments give equal results.
proof fn w3_injective(k1: int, k2: int, w: int)
    requires
        w >= 1,
        row_of(k1, w) == row_of(k2, w),
        col_of(k1, w) == col_of(k2, w),
    ensures
        k1 == k2,
{
    w2_left_inverse(k1, w);  // ◀ W3
    w2_left_inverse(k2, w);  // ◀ W3
}

} // verus!
