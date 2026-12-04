/* Guide for M139 (Arithmetic shift right is floor division).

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
  - From a terminal: `tools/check-file verus/medium/11_hardware_arithmetic_and_isa_models/M139_arithmetic_shift_floors/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M139` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no signed words, no
arithmetic shift: a division fact on int, and rounding an address down to a page boundary).
Assumed: Verus basics (proof fn, requires/ensures, spec fn, u16/u32, int), E112's guarded
bit-vector facts written as sums, E051's shift lemmas and pow2, and the div_mod identity and its
converse (E030, M026, M138). R1, R2, R4 and R5 review those; R3 and R6 are new, and so is the
negative quotient in R5 and W1.
*/
use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma_pow2_pos};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};
use vstd::arithmetic::mul::lemma_mul_is_distributive_sub;
use vstd::bits::lemma_u32_shr_is_div;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec fns of its own: halfwords h: u16, words a: u32, and plain ints a, d, q, r.

// ==== Part R ==================================================================================

// R1 · `lemma_pow2_pos(k);` changes the CONTEXT: afterwards pow2(k) > 0 is known. vstd's pow2 is
// defined through a general power function, and the verifier does not see that it is positive.
// Every fact about `/` or `%` by pow2(k) needs it: for a positive divisor d the verifier knows
// 0 <= a % d < d by itself, and the div_mod lemmas require d != 0.
proof fn r1_pos(a: int, k: nat)
    ensures
        0 <= a % (pow2(k) as int) < pow2(k),
{
    // ? assert(pow2(k) > 0);
    lemma_pow2_pos(k);  // ◀ R1
}

// R2 · `lemma_u32_shr_is_div(a, k);` (k < 32) changes the CONTEXT: afterwards
// (a >> k) == a as nat / pow2(k as nat) is known. Outside bit_vector `>>` has no arithmetic
// meaning; vstd proves this link once, and the call puts it in the context at (a, k).
proof fn r2_shr(a: u32, k: u32)
    requires
        k < 32,
    ensures
        (a >> k) <= a,
{
    lemma_pow2_pos(k as nat);
    // ? assert((a >> k) <= a);
    lemma_u32_shr_is_div(a, k);  // ◀ R2
}

// R3 · `!h` (bitwise NOT) flips every bit. Like `|` and `^`, it means nothing to the ordinary
// solver. The bit-vector fact `h + !h == 0xFFFF` (no bit position carries) changes the CONTEXT in
// a form the ordinary solver can compute with: `+` is int arithmetic, so it now knows !h as a
// number. The same fact written with `^` is true and useless to it.
proof fn r3_not(h: u16)
    ensures
        (!h) as int == 0xFFFF - h,
{
    assert(!h == 0xFFFFu16 ^ h) by (bit_vector);
    // ? assert((!h) as int == 0xFFFF - h);
    assert(h + !h == 0xFFFFu16) by (bit_vector);  // ◀ R3
    // ? assert(h >= 0x8000 ==> !h < 0x8000);
}

// R4 · `lemma_fundamental_div_mod(a, d);` (d != 0) changes the CONTEXT: afterwards
// a == d * (a / d) + a % d is known. For a divisor that is a variable, the verifier knows only
// bounds on a / d and a % d, not this link between them.
proof fn r4_identity(a: int, d: int)
    requires
        d > 0,
    ensures
        d * (a / d) <= a,
{
    // ? assert(d * (a / d) <= a);
    lemma_fundamental_div_mod(a, d);  // ◀ R4
    // ? assert(a - d < d * (a / d));
}

// R5 · `lemma_fundamental_div_mod_converse(a, d, q, r);` adds its requires to the GOAL LIST
// (d != 0, 0 <= r < d, a == q * d + r) and then changes the CONTEXT: q == a / d and r == a % d.
// It is how to compute a floor quotient you can already name. Spec `/` on int is Euclidean
// (7 / -2 == -3), which is floor division when the divisor is positive, also for a negative a:
// -1 / d is -1 for every d > 0, not 0 as Rust's i32 `/` would give.
proof fn r5_converse(d: int)
    requires
        d > 0,
    ensures
        (-1int) / d == -1,
{
    // ? assert(-7int / 2 == -4);
    // ? assert((-1int) / d == -1);
    lemma_fundamental_div_mod_converse(-1, d, -1, d - 1);  // ◀ R5
}

// R6 · `lemma_mul_is_distributive_sub(d, q, 2);` changes the CONTEXT: afterwards
// d * (q - 2) == d * q - d * 2 is known. The ordinary solver does not distribute a product of two
// unknowns over a sum or difference, so it cannot turn R4's d * q into the (q - 2) * d that R5's
// requires mentions. vstd proves the distributive law once; the call puts it in the context at
// these arguments. Pick the call whose right side has R4's product d * q.
proof fn r6_regroup(a: int, d: int, q: int, r: int)
    requires
        a == d * q + r,
    ensures
        a - 2 * d == (q - 2) * d + r,
{
    // ? assert((q - 2) * d == d * q - 2 * d);
    lemma_mul_is_distributive_sub(d, q, 2);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R4 + R6 + R5: one period less, one quotient less: (a - d) / d == a / d - 1. Name the
// quotient q = a / d. The identity for a (R4) gives a == d * q + a % d. The converse at a - d
// with quotient q - 1 and the same remainder (R5) needs a - d == (q - 1) * d + a % d, which needs
// the product split (R6) with R4's d * q on its right side.
proof fn w1_one_less(a: int, d: int)
    requires
        d > 0,
    ensures
        (a - d) / d == a / d - 1,
{
    lemma_fundamental_div_mod(a, d);  // ◀ W1
    let q = a / d;
    // ? assert(a - d == (q - 1) * d + a % d);
    lemma_mul_is_distributive_sub(d, q, 1);  // ◀ W1
    lemma_fundamental_div_mod_converse(a - d, d, q - 1, a % d);  // ◀ W1
}

// W2 · R1 + R2 + R4: round an address a down to a boundary of 2^k-byte pages. The page start
// pow2(k) * (a >> k) is at most a, and a is less than one page past it.
proof fn w2_page_start(a: u32, k: u32)
    requires
        k < 32,
    ensures
        pow2(k as nat) * (a >> k) <= a,
        a - pow2(k as nat) * (a >> k) < pow2(k as nat),
{
    lemma_pow2_pos(k as nat);  // ◀ W2
    lemma_u32_shr_is_div(a, k);  // ◀ W2
    lemma_fundamental_div_mod(a as int, pow2(k as nat) as int);  // ◀ W2
}

} // verus!
