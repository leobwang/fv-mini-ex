/* Guide for H012 (Inverse mod 2^32 by Newton–Hensel lifting).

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
  - From a terminal: `tools/check-file verus/hard/02_machine_arithmetic_and_overflow/H012_inverse_mod_2_32_newton_hensel/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H012` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no inverses, no Newton step,
no modulus 2^32).
Assumed: Verus basics (fn, proof fn, requires/ensures, u16/u32, `as int`, spec arithmetic on int);
spec `/` and `%` on int (for m > 0: 0 <= x % m < m); E040 (ghost parameters `Ghost(k): Ghost<T>`);
E043 (wrapping methods); E050 (`assert … by (bit_vector) requires …`); M021
(lemma_fundamental_div_mod, `assert … by (nonlinear_arith) requires …`). R1–R3 recall those.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::arithmetic::div_mod::lemma_mod_mod;
use vstd::arithmetic::div_mod::lemma_mod_multiples_vanish;
use vstd::arithmetic::div_mod::lemma_mul_mod_noop_right;
use vstd::arithmetic::div_mod::lemma_small_mod;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries work on 16-bit words (u16, whose range is 0 .. 0x1_0000; wrapping arithmetic
// on u16 is arithmetic modulo 0x1_0000 = 2^16) and on plain ints. r7_double below is a helper for
// R7 only.

// ==== Part R ==================================================================================

// R1 · `x.wrapping_mul(y)` and `x.wrapping_sub(y)` change the CONTEXT: on u16 their results are
// (x * y) % 0x1_0000 and (x - y) % 0x1_0000, the exact int result reduced into 0 .. 0x1_0000.
// They add no overflow goal. With a LITERAL modulus the verifier also drops an inner % by itself:
// (a - (b * c) % 0x1_0000) % 0x1_0000 is known to equal (a - b * c) % 0x1_0000.
fn r1_mul_sub(a: u16, b: u16, c: u16) -> (r: u16)
    ensures
        r == (a - (b * c) % 0x1_0000) % 0x1_0000,
{
    let mut r: u16 = 0;
    // ? let bad: u16 = a - b * c;
    r = a.wrapping_sub(b.wrapping_mul(c));  // ◀ R1
    // ? assert(r == (a - b * c) % 0x1_0000);
    r
}

// R2 · `assert(F) by (bit_vector) requires A;` changes the GOAL: F is proved by the bit-vector
// solver from A alone, which settles facts about the LOW BITS of a product (`% 4` of a product
// of words) that the ordinary solver and nonlinear_arith do not. In bit_vector, `a * b` on u16 is
// the exact product (it does not wrap): a * b >= a below holds.
proof fn r2_low_bits(a: u16, b: u16)
    requires
        a % 4 == 3,
        b % 4 == 3,
    ensures
        (a * b) % 4 == 1,
{
    // ? assert((a * b) % 4 == 1) by (nonlinear_arith) requires a % 4 == 3, b % 4 == 3;
    // ? assert(a * b >= a) by (bit_vector) requires b > 0;
    assert((a * b) % 4 == 1) by (bit_vector) requires a % 4 == 3, b % 4 == 3;  // ◀ R2
}

// R3 · `assert(E) by (nonlinear_arith) requires x == d * k + 1;` after
// `lemma_fundamental_div_mod(x, d)` changes the CONTEXT: E, a product multiplied out, becomes
// known. The lemma (requires d != 0) gives x == d * (x / d) + x % d, which with x % d == 1 and
// k = x / d is x == d * k + 1 (the first probe sits before the lemma). The nonlinear_arith step
// sees only its `requires`, and each listed fact is first a goal there, so the lemma must come
// first: without it the step fails with "requires not satisfied".
proof fn r3_square_form(x: int, d: int)
    requires
        d > 0,
        x % d == 1,
    ensures
        x * x == d * (d * (x / d) * (x / d) + 2 * (x / d)) + 1,
{
    let k = x / d;
    // ? assert(x == d * k + 1);
    lemma_fundamental_div_mod(x, d);
    // ? assert(x * x == d * (d * k * k + 2 * k) + 1);
    assert(x * x == d * (d * k * k + 2 * k) + 1) by (nonlinear_arith) requires x == d * k + 1;  // ◀ R3
}

// R4 · `lemma_mod_multiples_vanish(j, b, m)` (requires 0 < m) and `lemma_small_mod(b, m)`
// (requires b < m, for m: nat) change the CONTEXT: the first gives (m * j + b) % m == b % m (a
// multiple of m vanishes), the second b % m == b. With a VARIABLE modulus m neither is known by
// itself. Together: anything of the form m * j + 1 is 1 modulo m, for m > 1.
proof fn r4_vanish(a: int, m: int, j: int)
    requires
        m > 1,
        a == m * j + 1,
    ensures
        a % m == 1,
{
    // ? assert(a % m == 1int % m);
    lemma_mod_multiples_vanish(j, 1, m);  // ◀ R4
    lemma_small_mod(1, m as nat);  // ◀ R4
}

// R5 · `lemma_mul_mod_noop_right(x, y, m)` (requires 0 < m) changes the CONTEXT: it adds
// (x * (y % m)) % m == (x * y) % m, so a factor that was already reduced mod m may be replaced by
// the unreduced one. The verifier does not move % through a product by itself, even with a literal
// modulus. Pick x and y so that the lemma's product is literally the term you have.
proof fn r5_mul_noop(x: int, y: int)
    ensures
        (x * (y % 0x1_0000)) % 0x1_0000 == (x * y) % 0x1_0000,
{
    lemma_mul_mod_noop_right(x, y, 0x1_0000);  // ◀ R5
}

// R6 · `lemma_mod_mod(v, t, c)` (requires 0 < t, 0 < c) changes the CONTEXT: it adds
// (v % (t * c)) % t == v % t. Reducing modulo a multiple of t first loses nothing modulo t. The
// lemma speaks about the product t * c, so the larger modulus must be KNOWN to be t * c.
proof fn r6_mod_mod(v: int, t: int, c: int)
    requires
        t > 0,
        c > 0,
    ensures
        (v % (t * c)) % t == v % t,
{
    lemma_mod_mod(v, t, c);  // ◀ R6
}

// R7 · an exec helper with a `Ghost(k): Ghost<int>` parameter changes the GOAL LIST at each call:
// the caller picks k (here a literal), the callee's `requires` become goals at that k, and its
// `ensures` at that k become known. A ghost bound handed from one call to the next works like a
// loop invariant written out by hand. With a wrong k the call fails its precondition.
fn r7_double(x: u16, Ghost(k): Ghost<int>) -> (y: u16)
    requires
        x <= k,
        k <= 0x7FFF,
    ensures
        y == 2 * x,
        y <= 2 * k,
{
    x * 2
}

fn r7_chain(x: u16) -> (r: u16)
    requires
        x <= 3,
    ensures
        r == 4 * x,
{
    let mut r: u16 = 0;
    let y = r7_double(x, Ghost(3));
    // ? r = r7_double(y, Ghost(3));
    r = r7_double(y, Ghost(6));  // ◀ R7
    r
}

// ==== Part W ==================================================================================

// W1 · R1 + R5: a wrapped multiply-add on u16 is the exact a * (b + c) reduced modulo 2^16. The
// wrapping specs (R1) give a * ((b + c) % 0x1_0000) % 0x1_0000; R5 removes the inner %.
fn w1_mul_add(a: u16, b: u16, c: u16) -> (r: u16)
    ensures
        r == (a * (b + c)) % 0x1_0000,
{
    let r = a.wrapping_mul(b.wrapping_add(c));
    proof {
        lemma_mul_mod_noop_right(a as int, b + c, 0x1_0000);  // ◀ W1
    }
    r
}

// W2 · R3 + R4: a square of a number that is 1 modulo d is again 1 modulo d (d > 1). Write
// x == d * k + 1 (R3), multiply out x * x as d * (…) + 1 (R3), and let the multiple of d vanish (R4).
proof fn w2_square_stays_one(x: int, d: int)
    requires
        d > 1,
        x % d == 1,
    ensures
        (x * x) % d == 1,
{
    let k = x / d;
    lemma_fundamental_div_mod(x, d);
    assert(x * x == d * (d * k * k + 2 * k) + 1) by (nonlinear_arith) requires x == d * k + 1;  // ◀ W2
    lemma_mod_multiples_vanish(d * k * k + 2 * k, 1, d);  // ◀ W2
    lemma_small_mod(1, d as nat);
}

// W3 · R3 + R6 + R4: from v % m == 1 and t dividing m (m % t == 0, t > 1), v % t == 1. To use
// R6, the verifier must know m == t * (m / t): lemma_fundamental_div_mod(m, t) gives it.
proof fn w3_one_modulo_a_divisor(v: int, m: int, t: int)
    requires
        m > 0,
        t > 1,
        m % t == 0,
        v % m == 1,
    ensures
        v % t == 1,
{
    lemma_fundamental_div_mod(m, t);  // ◀ W3
    lemma_mod_mod(v, t, m / t);  // ◀ W3
    lemma_small_mod(1, t as nat);  // ◀ W3
}

} // verus!
