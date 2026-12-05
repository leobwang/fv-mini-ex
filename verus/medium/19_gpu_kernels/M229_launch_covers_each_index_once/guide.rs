/* Guide for M229 (Each element owned by exactly one thread).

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
  - From a terminal: `tools/check-file verus/medium/19_gpu_kernels/M229_launch_covers_each_index_once/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M229` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (memory pages, not threads).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, int), spec `/` and `%` on int,
`exists` (E014). The problem bans nonlinear_arith, so this guide does not use it either.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{
    lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_div_plus_one,
    lemma_div_is_ordered,
};
use vstd::arithmetic::mul::{
    lemma_mul_inequality, lemma_mul_is_distributive_add_other_way, lemma_mul_is_commutative,
};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Memory in pages of s bytes: page p starts at byte page_start(p, s) = p * s and holds the bytes
// page_start(p, s) to page_start(p, s) + s - 1.
pub open spec fn page_start(p: int, s: int) -> int {
    p * s
}

// ==== Part R ==================================================================================

// R1 · `lemma_mul_inequality(x, y, z);` (x <= y, z >= 0) adds its requires to the GOAL LIST and
// then changes the CONTEXT: afterwards x * z <= y * z is known. To the verifier a product of two
// unknowns is an opaque number, so it cannot compare x * z with y * z by itself.
proof fn r1_mul_le(x: int, y: int, z: int)
    requires
        x <= y,
        z >= 0,
    ensures
        x * z <= y * z,
{
    // ? assert(x * z <= y * z);
    lemma_mul_inequality(x, y, z);  // ◀ R1
}

// R2 · `lemma_mul_is_distributive_add_other_way(x, y, z);` changes the CONTEXT: afterwards
// (y + z) * x == y * x + z * x is known. The sum stands on the LEFT of the product and x, the
// factor on the right, is the first argument. (p + 1) * s is one opaque product; the lemma at
// (s, p, 1) splits it into p * s + 1 * s, and 1 * s == s the verifier does know.
proof fn r2_distrib(p: int, s: int)
    ensures
        (p + 1) * s == p * s + s,
{
    // ? assert((p + 1) * s == p * s + s);
    lemma_mul_is_distributive_add_other_way(s, p, 1);  // ◀ R2
}

// R3 · to prove `exists|k: int| … #[trigger] f(k) …`, mention the trigger term at a witness w:
// `assert(f(w) == …);` changes the CONTEXT. The verifier never guesses a witness; it tries only
// the values at which the trigger term f(…) already appears. Once f(w) appears and the body holds
// at w, the exists is proved.
proof fn r3_witness(s: int)
    requires
        s > 0,
    ensures
        exists|p: int| 0 <= p && #[trigger] page_start(p, s) == 3 * s,
{
    // ? assert(exists|p: int| 0 <= p && page_start(p, s) == 3 * s);
    assert(page_start(3, s) == 3 * s);  // ◀ R3
}

// R4 · `lemma_fundamental_div_mod(a, d);` (d != 0) changes the CONTEXT: afterwards
// a == d * (a / d) + a % d is known. For a divisor that is a variable, the verifier knows only
// bounds by itself (0 <= a % d < d, and 0 <= a / d for a >= 0), not this link between / and %.
proof fn r4_identity(a: int, d: int)
    requires
        d > 0,
    ensures
        d * (a / d) <= a,
{
    // ? assert(0 <= a % d < d);
    // ? assert(d * (a / d) <= a);
    lemma_fundamental_div_mod(a, d);  // ◀ R4
}

// R5 · `lemma_mul_is_commutative(x, y);` changes the CONTEXT: afterwards x * y == y * x is
// known. After R4 the verifier knows d * (a / d) + a % d, but a goal written (a / d) * d is a
// different term to it. Whether it reorders such a product by itself is not reliable: here,
// after the R4 call, it does not, so call the lemma.
proof fn r5_commute(a: int, d: int)
    requires
        d > 0,
    ensures
        (a / d) * d + a % d == a,
{
    lemma_fundamental_div_mod(a, d);
    // ? assert(d * (a / d) == (a / d) * d);
    // ? assert((a / d) * d + a % d == a);
    lemma_mul_is_commutative(d, a / d);  // ◀ R5
}

// R6 · `lemma_div_plus_one(x, d);` (d > 0) changes the CONTEXT: afterwards
// 1 + x / d == (d + x) / d is known. Adding one divisor adds one to the quotient; the verifier
// does not see that for a variable d.
proof fn r6_plus_one(x: int, d: int)
    requires
        d > 0,
    ensures
        x / d < (d + x) / d,
{
    // ? assert(x / d < (d + x) / d);
    lemma_div_plus_one(x, d);  // ◀ R6
}

// R7 · `lemma_div_is_ordered(x, y, d);` (x <= y, d > 0) changes the CONTEXT: afterwards
// x / d <= y / d is known. Dividing by the same positive d keeps <=; for a variable d the
// verifier does not see it by itself.
proof fn r7_ordered(x: int, y: int, d: int)
    requires
        x <= y,
        d > 0,
    ensures
        x / d <= y / d,
{
    // ? assert(x / d <= y / d);
    lemma_div_is_ordered(x, y, d);  // ◀ R7
}

// R8 · `lemma_fundamental_div_mod_converse(x, d, q, r);` adds its requires to the GOAL LIST
// (d != 0, 0 <= r < d, x == q * d + r) and then changes the CONTEXT: q == x / d and r == x % d.
// So a quotient and a remainder in [0, d) are determined by x: the split of x is unique.
proof fn r8_converse(q: int, r: int, d: int)
    requires
        d > 0,
        0 <= r < d,
    ensures
        (q * d + r) / d == q,
{
    // ? assert((q * d + r) / d == q);
    lemma_fundamental_div_mod_converse(q * d + r, d, q, r);  // ◀ R8
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: page p ends no later than a later page q starts. One page more still fits
// below page q: (p + 1) * s <= q * s (R1, at p + 1 <= q), and (p + 1) * s is p * s + s (R2).
proof fn w1_page_end(p: int, q: int, s: int)
    requires
        p < q,
        s >= 0,
    ensures
        page_start(p, s) + s <= page_start(q, s),
{
    lemma_mul_inequality(p + 1, q, s);  // ◀ W1
    lemma_mul_is_distributive_add_other_way(s, p, 1);  // ◀ W1
}

// W2 · R4 + R5 + R3: every byte a >= 0 lies in some page. The witness is page a / s: the division
// identity (R4), turned round to the order page_start writes (R5), then the trigger term at the
// witness (R3).
proof fn w2_page_of(a: int, s: int)
    requires
        s > 0,
        0 <= a,
    ensures
        exists|p: int| 0 <= p && #[trigger] page_start(p, s) <= a < page_start(p, s) + s,
{
    lemma_fundamental_div_mod(a, s);  // ◀ W2
    lemma_mul_is_commutative(s, a / s);  // ◀ W2
    assert(page_start(a / s, s) <= a);  // ◀ W2
}

// W3 · R6 + R7: an address at least one page further on lies in a later page. One page more is
// one quotient more (R6), and the rest of the distance cannot lower the quotient (R7).
proof fn w3_later_page(x: int, y: int, d: int)
    requires
        d > 0,
        x + d <= y,
    ensures
        x / d < y / d,
{
    lemma_div_plus_one(x, d);  // ◀ W3
    lemma_div_is_ordered(d + x, y, d);  // ◀ W3
}

} // verus!
