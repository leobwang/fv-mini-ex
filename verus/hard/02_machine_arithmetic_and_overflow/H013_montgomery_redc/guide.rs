/* Guide for H013 (Montgomery reduction and multiplication (R = 2^64)).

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
  - From a terminal: `tools/check-file verus/hard/02_machine_arithmetic_and_overflow/H013_montgomery_redc/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H013` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no REDC, no Montgomery form, no
inverse that is -1 mod 2^64).
Assumed: Verus basics (fn, requires/ensures, u32/u64/u128, `as int`, spec fn, proof fn, a
`proof { }` block in an exec fn); E083 (`/` and `%` by a literal, narrowing casts); M021
(`assert … by (nonlinear_arith) requires …`, multiplying out a product). R1, R5 and R8 recall them.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_mod_multiples_vanish;
use vstd::arithmetic::div_mod::lemma_mul_mod_noop_left;
use vstd::arithmetic::div_mod::lemma_mul_mod_noop_right;
use vstd::arithmetic::mul::lemma_mul_is_associative;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries work on u32 and u64 words and on int, with K = 2^32 (0x1_0000_0000) in place of
// the exercise's 2^64.

// ==== Part R ==================================================================================

// R1 · `(x % 0x1_0000_0000) as u32` changes the CONTEXT: a narrowing cast keeps the value only when
// Verus can show it fits, and `x % K` with a literal K is known to be below K. The bare
// truncation `x as u32` has an unknown value (it is NOT known to be x % 2^32).
fn r1_low_half(x: u64) -> (r: u32)
    ensures
        r == x % 0x1_0000_0000,
{
    let mut r: u32 = 0;
    r = (x % 0x1_0000_0000) as u32;  // ◀ R1
    // ? r = x as u32;
    // ? assert(x as u32 == x % 0x1_0000_0000);
    // ? assert((x / 0x1_0000_0000) as u32 == x / 0x1_0000_0000);
    r
}

// R2 · `x.wrapping_mul(y)` changes the CONTEXT: its result is (x * y) % 2^32 for u32, the exact
// product reduced. It adds no overflow goal, unlike an exec `x * y`.
fn r2_wrap_mul(x: u32, y: u32) -> (r: u32)
    ensures
        r == (x * y) % 0x1_0000_0000,
{
    let mut r: u32 = 0;
    // ? r = x * y;
    r = x.wrapping_mul(y);  // ◀ R2
    r
}

// R3 · `lemma_mul_mod_noop_left(x, y, m)` and `lemma_mul_mod_noop_right(x, y, m)` (vstd, require
// m > 0) change the CONTEXT: afterwards ((x % m) * y) % m == (x * y) % m, and (x * (y % m)) % m ==
// (x * y) % m. Verus does not move `% m` in or out of a product by itself, even for a literal m.
proof fn r3_low_bits_of_product(x: int, y: int)
    ensures
        (x * y) % 0x1_0000_0000 == ((x % 0x1_0000_0000) * (y % 0x1_0000_0000)) % 0x1_0000_0000,
{
    // ? assert((x * y) % 0x1_0000_0000 == ((x % 0x1_0000_0000) * y) % 0x1_0000_0000);
    lemma_mul_mod_noop_left(x, y, 0x1_0000_0000);  // ◀ R3
    lemma_mul_mod_noop_right(x % 0x1_0000_0000, y, 0x1_0000_0000);  // ◀ R3
}

// R4 · `lemma_mul_is_associative(a, b, c)` changes the CONTEXT: afterwards a * (b * c) ==
// (a * b) * c. Verus treats a product of variables as an opaque term and does not regroup it,
// so a fact about b * c says nothing about (a * b) * c until this call.
proof fn r4_regroup(a: int, b: int, c: int)
    requires
        b * c == 7,
    ensures
        (a * b) * c == 7 * a,
{
    // ? assert((a * b) * c == a * (b * c));
    lemma_mul_is_associative(a, b, c);  // ◀ R4
}

// R5 · an overflow budget changes the GOAL LIST: exec `x + y * d` adds the goal that the sum fits,
// and Verus does not multiply bounds by itself. One `nonlinear_arith` step bounds the product;
// the block sees only its `requires` (and the u32 range of y and d), so list d's bound there.
fn r5_budget(x: u64, y: u32, d: u32) -> (s: u64)
    requires
        x < 0x8000_0000_0000_0000,
        d < 0x8000_0000,
    ensures
        s == x + y * d,
{
    // ? assert(y * d < 0x8000_0000_0000_0000);
    // ? assert(y * d < 0x8000_0000_0000_0000) by (nonlinear_arith);
    assert(y * d < 0x8000_0000_0000_0000) by (nonlinear_arith) requires d < 0x8000_0000;  // ◀ R5
    x + y as u64 * d as u64
}

// R6 · `/` by a literal K changes the CONTEXT: s == (s / K) * K + s % K is known by itself. So a
// `requires s % K == 0` (or a lemma that gives it) makes the division exact: (s / K) * K == s.
// A shift `s >> 32` has no arithmetic meaning for Verus.
fn r6_exact_div(s: u64) -> (u: u64)
    requires
        s % 0x1_0000_0000 == 0,  // ◀ R6
    ensures
        u * 0x1_0000_0000 == s,
{
    let mut u: u64 = 0;
    // ? assert(s == (s / 0x1_0000_0000) * 0x1_0000_0000 + s % 0x1_0000_0000);
    u = s / 0x1_0000_0000;
    // ? u = s >> 32;
    u
}

// R7 · `lemma_mod_multiples_vanish(k, x, d)` (vstd, requires d > 0) changes the CONTEXT: afterwards
// (d * k + x) % d == x % d. Adding any multiple of d (k may be negative) keeps the class mod d.
// The lemma writes the product as d * k; the same sum with k * d written directly inside `%`
// is not matched to it.
proof fn r7_add_multiple(x: int, k: int, d: int)
    requires
        d > 0,
    ensures
        (x + d * k) % d == x % d,
{
    lemma_mod_multiples_vanish(k, x, d);  // ◀ R7
    // ? assert((x + k * d) % d == x % d);
}

// R8 · multiplying out, then R7, changes the CONTEXT: (x + d) * y == d * y + x * y needs
// `nonlinear_arith` (M021), and then the extra d * y is a multiple of d that R7 removes.
proof fn r8_shift_then_scale(x: int, d: int, y: int)
    requires
        d > 0,
    ensures
        ((x + d) * y) % d == (x * y) % d,
{
    // ? assert((x + d) * y == d * y + x * y);
    assert((x + d) * y == d * y + x * y) by (nonlinear_arith);  // ◀ R8
    lemma_mod_multiples_vanish(y, x * y, d);  // ◀ R8
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: multiplying by an inverse mod 2^32 undoes a multiplication. With
// (n * inv) % K == 1: ((x * n) % K * inv) % K == (x * n * inv) % K (R3 left), regroup (R4),
// == (x * ((n * inv) % K)) % K (R3 right) == x % K; Verus does the last step, since
// (n * inv) % K is the literal 1.
fn w1_undo(x: u32, n: u32, inv: u32) -> (r: u32)
    requires
        (n * inv) % 0x1_0000_0000 == 1,
    ensures
        r == x,
{
    let y = x.wrapping_mul(n);
    proof {
        lemma_mul_mod_noop_left(x * n, inv as int, 0x1_0000_0000);  // ◀ W1
        lemma_mul_is_associative(x as int, n as int, inv as int);  // ◀ W1
        lemma_mul_mod_noop_right(x as int, n * inv, 0x1_0000_0000);  // ◀ W1
    }
    y.wrapping_mul(inv)
}

// W2 · R1 + R6 + R7: halve modulo an odd d, the r < d with 2 * r ≡ x (mod d). If x is odd then
// x + d is even (d is odd), and adding d keeps the class (R7 with k = 1); `/ 2` is exact on an
// even number (R6), and the quotient fits in u32 (R1). (Montgomery's bit-serial form halves 64
// times; REDC does all 64 halvings in one step with ninv.)
fn w2_half_mod(x: u32, d: u32) -> (r: u32)
    requires
        d % 2 == 1,
        x < d,
    ensures
        r < d,
        (2 * r) % (d as int) == (x as int) % (d as int),
{
    let s: u64 = if x % 2 == 0 { x as u64 } else { x as u64 + d as u64 };
    proof {
        lemma_mod_multiples_vanish(1, x as int, d as int);  // ◀ W2
    }
    (s / 2) as u32
}

} // verus!
