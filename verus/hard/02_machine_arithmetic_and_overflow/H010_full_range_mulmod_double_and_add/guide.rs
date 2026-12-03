/* Guide for H010 (Modular multiplication for any 64-bit modulus without wider types).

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
  - From a terminal: `tools/check-file verus/hard/02_machine_arithmetic_and_overflow/H010_full_range_mulmod_double_and_add/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H010` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no addition mod m, no
multiplication mod m).
Assumed: Verus basics (fn, requires/ensures, u32/u64, `as int`, `as nat`, while loops with
invariants and decreases, spec fn, proof fn); spec `/` and `%` on int (for d > 0:
0 <= x % d < d); M019 (`assert … by (nonlinear_arith) requires …`); M021 (comparing against a
difference so that nothing overflows). R1 and R6 recall those two.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
use vstd::arithmetic::div_mod::lemma_small_mod;
use vstd::arithmetic::div_mod::lemma_add_mod_noop;
use vstd::arithmetic::div_mod::lemma_mul_mod_noop_left;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries work on u16/u32 words and on int values.

// ==== Part R ==================================================================================

// R1 · testing `x >= t - y` instead of `x + y >= t` changes the GOAL LIST: exec `x + y` adds the
// overflow goal x + y <= u32::MAX, false for large x and y; `t - y` adds only the underflow goal
// y <= t. Both tests mean the same.
fn r1_reaches(x: u32, y: u32, t: u32) -> (r: bool)
    requires
        y <= t,  // ◀ R1
    ensures
        r == (x + y >= t),
{
    // ? let bad: bool = x + y >= t;
    x >= t - y
}

// R2 · `lemma_fundamental_div_mod_converse(n, d, q, s)` (vstd; requires d != 0, 0 <= s < d,
// n == q * d + s) changes the CONTEXT: afterwards s == n % d and q == n / d are known. It names
// the remainder of n when you already know how many copies of d it holds. Here n holds d twice.
fn r2_minus_two(n: u32, d: u32) -> (s: u32)
    requires
        0 < d,
        2 * d <= n < 3 * d,
    ensures
        s == n % d,
{
    let s = n - d - d;
    // ? assert(s == n % d);
    // ? proof { lemma_fundamental_div_mod_converse(n as int, d as int, 1, (n - d) as int); }
    proof {
        lemma_fundamental_div_mod_converse(n as int, d as int, 2, s as int);  // ◀ R2
    }
    // ? assert(n / d == 2);
    s
}

// R3 · `lemma_small_mod(s as nat, d as nat)` (vstd; requires s < d, 0 < d; takes nat) changes the
// CONTEXT: afterwards s % d == s is known. With a variable d, Verus knows by itself only that
// s % d lies in [0, d), not that a value already below d is its own remainder.
fn r3_already_reduced(s: u32, d: u32) -> (r: u32)
    requires
        s < d,
    ensures
        r == s % d,
{
    // ? assert(s % d < d);
    // ? assert(s % d == s);
    // ? assert(0int % (d as int) == 0);
    proof {
        lemma_small_mod(s as nat, d as nat);  // ◀ R3
    }
    s
}

// R4 · `lemma_add_mod_noop(t, u, p)` (vstd; requires p > 0) changes the CONTEXT: afterwards
// ((t % p) + (u % p)) % p == (t + u) % p is known. A sum taken mod p only depends on its terms
// mod p. Here: two clocks that agree mod p still agree after both move on by u.
proof fn r4_shift_clocks(t: int, t2: int, u: int, p: int)
    requires
        p > 0,
        t % p == t2 % p,
    ensures
        (t + u) % p == (t2 + u) % p,
{
    // ? assert((t + u) % p == (t2 + u) % p);
    lemma_add_mod_noop(t, u, p);  // ◀ R4
    lemma_add_mod_noop(t2, u, p);  // ◀ R4
}

// R5 · `lemma_mul_mod_noop_left(t, u, p)` (vstd; requires p > 0) changes the CONTEXT: afterwards
// (t % p) * u % p == t * u % p is known. The left factor of a product taken mod p may be reduced
// mod p first. Here: two values that agree mod p still agree after both are scaled by u.
proof fn r5_scale_clocks(t: int, t2: int, u: int, p: int)
    requires
        p > 0,
        t % p == t2 % p,
    ensures
        (t * u) % p == (t2 * u) % p,
{
    // ? assert((t * u) % p == (t2 * u) % p);
    lemma_mul_mod_noop_left(t, u, p);  // ◀ R5
    lemma_mul_mod_noop_left(t2, u, p);  // ◀ R5
}

// R6 · `assert(F) by (nonlinear_arith) requires E;` with E the division equation of the case at
// hand changes the GOAL: prove F from E alone. Verus knows j == 3 * (j / 3) + j % 3 for the literal
// 3, but not how a product y * j splits along it; the nonlinear block does, given the equation.
// It sees nothing else (not the function's `requires`), so the equation goes in its `requires`.
proof fn r6_split_by_thirds(y: int, j: int)
    requires
        j % 3 == 2,
    ensures
        y * j == (3 * y) * (j / 3) + 2 * y,
{
    // ? assert(j == 3 * (j / 3) + 2);
    // ? assert(y * j == (3 * y) * (j / 3) + 2 * y);
    // ? assert(y * j == (3 * y) * (j / 3) + 2 * y) by (nonlinear_arith);
    assert(y * j == (3 * y) * (j / 3) + 2 * y) by (nonlinear_arith) requires j == 3 * (j / 3) + 2;  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: subtraction mod t, (x - y) mod t for x, y < t. When x >= y the difference is
// already reduced (R3). Otherwise the answer is x - y + t, computed as x + (t - y) so that no step
// leaves u32 (R1's idea), and it is the remainder for the quotient -1 (R2).
fn w1_sub_mod(x: u32, y: u32, t: u32) -> (r: u32)
    requires
        x < t,
        y < t,
    ensures
        r == (x - y) % (t as int),
{
    if x >= y {
        proof {
            lemma_small_mod((x - y) as nat, t as nat);  // ◀ W1
        }
        x - y
    } else {
        // ? let bad: u32 = x + t - y;
        let r = x + (t - y);
        proof {
            lemma_fundamental_div_mod_converse(x - y, t as int, -1, r as int);  // ◀ W1
        }
        r
    }
}

// W2 · R5 + R4: a sum of two products mod p, with the left factor of each reduced mod p first.
// R5 reduces each product; R4 then compares the two sums term by term.
proof fn w2_two_products(t: int, u: int, v: int, w: int, p: int)
    requires
        p > 0,
    ensures
        ((t % p) * u + (v % p) * w) % p == (t * u + v * w) % p,
{
    lemma_mul_mod_noop_left(t, u, p);  // ◀ W2
    lemma_mul_mod_noop_left(v, w, p);  // ◀ W2
    lemma_add_mod_noop((t % p) * u, (v % p) * w, p);  // ◀ W2
    lemma_add_mod_noop(t * u, v * w, p);  // ◀ W2
}

// W3 · R6 + a loop on a halving counter: Russian peasant multiplication, with no modulus. Each pass
// halves k and doubles x, and adds x to r when k is odd, so r + x * k never changes. R6's split,
// for 2 instead of 3, carries the invariant over one pass; one per branch of k % 2.
fn w3_peasant(x0: u16, k0: u16) -> (r: u64)
    ensures
        r == x0 * k0,
{
    let mut x: u64 = x0 as u64;
    let mut k: u16 = k0;
    let mut r: u64 = 0;
    assert(x0 * k0 <= 0xFFFE_0001) by (nonlinear_arith) requires x0 <= 0xFFFF, k0 <= 0xFFFF;  // ◀ W3
    while k > 0
        invariant
            x0 * k0 <= 0xFFFE_0001,
            r + x * k == x0 * k0,
        decreases k,
    {
        assert(x <= x * k) by (nonlinear_arith) requires k >= 1;  // ◀ W3
        if k % 2 == 1 {
            assert(x * k == (2 * x) * (k / 2) + x) by (nonlinear_arith) requires k == 2 * (k / 2) + 1;  // ◀ W3
            r = r + x;
        } else {
            assert(x * k == (2 * x) * (k / 2)) by (nonlinear_arith) requires k == 2 * (k / 2);  // ◀ W3
        }
        x = x + x;
        k = k / 2;
    }
    r
}

} // verus!
