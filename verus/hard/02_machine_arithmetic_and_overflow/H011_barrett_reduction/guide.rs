/* Guide for H011 (Barrett reduction for a 64-bit word).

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
  - From a terminal: `tools/check-file verus/hard/02_machine_arithmetic_and_overflow/H011_barrett_reduction/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H011` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no 2^64 reciprocal, no
subtract-once correction).
Assumed: Verus basics (fn, requires/ensures, u32/u64/u128, `as int`, spec fn, proof fn, lemma
calls in `proof { }` blocks); M021 (lemma_fundamental_div_mod, `assert … by (nonlinear_arith)
requires …`, multiplying out (q + 1) * b); E083 (a tight product bound before a widened multiply,
splitting by `/` by a literal). R1, R2, R3 and R5 recall those on the shapes this exercise needs.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries work on 32-bit words, on the literal 2^32 = 0x1_0000_0000 (one width down
// from the exercise's 2^64) and on plain int facts.

// ==== Part R ==================================================================================

// R1 · `lemma_fundamental_div_mod(0x1_0000_0000int, d)` with a LITERAL dividend and a variable
// divisor changes the CONTEXT: afterwards d * (2^32 / d) + 2^32 % d == 2^32 is known. Before it,
// Verus knows only bounds on each part (0 <= 2^32 / d <= 2^32, 0 <= 2^32 % d < d): the sign of
// the quotient needs no step. A literal wider than every machine type next to a variable needs
// the `int` suffix (without it: "type annotations needed").
proof fn r1_reciprocal_gap(d: int)
    requires
        d > 0,
    ensures
        0x1_0000_0000 - d < d * (0x1_0000_0000int / d),
{
    // ? assert(0x1_0000_0000int / d >= 0);
    // ? assert(0x1_0000_0000int / d <= 0x1_0000_0000);
    // ? assert(d * (0x1_0000_0000int / d) <= 0x1_0000_0000);
    lemma_fundamental_div_mod(0x1_0000_0000int, d);  // ◀ R1
    // ? assert((0x1_0000_0000int / d) * d <= 0x1_0000_0000);
}

// R2 · `assert(F) by (nonlinear_arith) requires A, B, …;` changes the GOAL: F is proved from the
// listed facts alone, with reasoning about products. Chaining two product inequalities through
// a shared factor (multiply one by k, then use the other) is such a step. Every sign fact the
// chain multiplies by must be listed too: the block sees nothing else.
proof fn r2_scale_back(a: int, b: int, w: int, k: int)
    requires
        a * 1000 <= b * w,
        w * k <= 1000,
        b >= 0,
        k > 0,
    ensures
        a * k <= b,
{
    // ? assert(a * k <= b) by (nonlinear_arith);
    // ? assert(a * k <= b) by (nonlinear_arith) requires a * 1000 <= b * w, w * k <= 1000, k > 0;
    assert(a * k <= b) by (nonlinear_arith) requires a * 1000 <= b * w, w * k <= 1000, b >= 0, k > 0;  // ◀ R2
}

// R3 · a product bound, `/` by a literal, then a narrowing cast change the GOAL LIST and the
// CONTEXT. Exec `(x as u64) * (w as u64)` adds an overflow goal that the bounds of x and w do not
// prove: a `nonlinear_arith` bound on x * w first. Then for the literal K = 2^32, p == p / K * K +
// p % K is known, so p / K brackets p from both sides (p / K * K <= p < (p / K + 1) * K), the
// quotient's range follows and `(p / K) as u32` keeps its value. `p >> 32`
// and the truncating `p as u32` have unknown values.
fn r3_high_word(x: u32, w: u32) -> (h: u32)
    ensures
        h == (x * w + x) / 0x1_0000_0000,
{
    assert(x * w <= u32::MAX * u32::MAX) by (nonlinear_arith);  // ◀ R3
    let p: u64 = (x as u64) * (w as u64) + (x as u64);
    // ? assert(p / 0x1_0000_0000 * 0x1_0000_0000 <= p);
    // ? assert(p < (p / 0x1_0000_0000 + 1) * 0x1_0000_0000);
    // ? assert(p / 0x1_0000_0000 < 0x1_0000_0000);
    // ? assert(((p >> 32) as u32) == p / 0x1_0000_0000);
    // ? assert((p as u32) == p % 0x1_0000_0000);
    (p / 0x1_0000_0000) as u32
}

// R4 · `lemma_fundamental_div_mod_converse(x, d, k, s)` (vstd; requires d != 0, 0 <= s < d and
// x == k * d + s) changes the CONTEXT: afterwards k == x / d and s == x % d are known. Quotient
// and remainder are unique: any split of x into a multiple of d plus something in [0, d) IS the
// division. Without it Verus does not conclude this from the equation.
proof fn r4_converse(x: int, d: int, k: int, s: int)
    requires
        d > 0,
        x == k * d + s,
        0 <= s < d,
    ensures
        k == x / d,
{
    // ? assert(s == x % d);
    lemma_fundamental_div_mod_converse(x, d, k, s);  // ◀ R4
    // ? assert(s == x % d && k == x / d);
}

// R5 · `assert((k - 1) * d == k * d - d) by (nonlinear_arith);` changes the CONTEXT: Verus does
// not multiply out a product of a sum or difference by itself (M021's R3). Afterwards a fact
// about k * d carries over to (k - 1) * d by linear reasoning.
proof fn r5_multiply_out(k: int, d: int, z: int)
    requires
        z == k * d,
    ensures
        (k - 1) * d == z - d,
{
    // ? assert((k - 1) * d == k * d - d);
    assert((k - 1) * d == k * d - d) by (nonlinear_arith);  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: scaling by the reciprocal w = floor(2^32 / d) and dividing by 2^32 never
// overshoots x / d. R1 brackets w (d * w <= 2^32); the bracket of e = floor(x * w / 2^32) by the
// literal is known by itself; one nonlinear_arith step chains the two (R2).
proof fn w1_scaled_estimate_low(x: int, d: int, w: int, e: int)
    requires
        x >= 0,
        d > 0,
        w == 0x1_0000_0000int / d,
        e == (x * w) / 0x1_0000_0000int,
    ensures
        e * d <= x,
{
    lemma_fundamental_div_mod(0x1_0000_0000int, d);  // ◀ W1
    assert(d * w <= 0x1_0000_0000);
    // ? assert(e * 0x1_0000_0000 <= x * w);
    assert(e * d <= x) by (nonlinear_arith) requires e * 0x1_0000_0000 <= x * w, d * w <= 0x1_0000_0000, x >= 0, d > 0;  // ◀ W1
}

// W2 · R4 + R5: correcting a quotient estimate k that is one TOO LARGE (x < k * d <= x + d) by
// adding d back: the remainder is d - (k * d - x). The requires bound the product term k * d
// itself, so the widened multiply needs no nonlinear_arith bound (unlike R3). Multiply out
// (k - 1) * d (R5), then the converse names the remainder (R4).
// In ghost code, arithmetic on machine integers is on int: `k - 1` with k: u32 is an int (it
// may be -1), so it goes to the lemma's int parameter with no cast.
fn w2_add_back(x: u32, d: u32, k: u32) -> (r: u32)
    requires
        d > 0,
        x < k * d,
        k * d <= x + d,
    ensures
        r == x % d,
{
    // ? assert(k * d < 0x2_0000_0000);
    // ? let bad: u32 = k * d;
    let t: u64 = (k as u64) * (d as u64) - (x as u64);
    let r: u32 = d - (t as u32);
    proof {
        assert((k - 1) * d == k * d - d) by (nonlinear_arith);  // ◀ W2
        lemma_fundamental_div_mod_converse(x as int, d as int, k - 1, r as int);  // ◀ W2
        // ? let km1: int = k - 1;
    }
    r
}

} // verus!
