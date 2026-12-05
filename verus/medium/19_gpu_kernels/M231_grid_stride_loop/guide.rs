/* Guide for M231 (Grid-stride loop visits its residue class).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition, an invariant or a lemma call fails, the ✔/✘ tree under the error
    (--expand-errors) shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/19_gpu_kernels/M231_grid_stride_loop/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M231` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (framebuffer rows, not threads).
Assumed: Verus basics (fn, proof fn, requires/ensures, while loops with invariants and decreases,
Vec and push, int), loop isolation (M037 R3), "every entry pushed so far is right" (M037 R7),
spec `/` and `%` on int. The problem bans nonlinear_arith, so this guide does not use it either.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};
use vstd::arithmetic::mul::{
    lemma_mul_is_distributive_add_other_way, lemma_mul_is_commutative,
    lemma_mul_strict_inequality_converse,
};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A framebuffer whose rows are w bytes apart (the row pitch, w > 0): row r starts at byte
// row_start(r, w) = r * w.
pub open spec fn row_start(r: int, w: int) -> int {
    r * w
}

// ==== Part R ==================================================================================

// R1 · a counter that steps by a u32 amount, kept in a u64, changes the GOAL: `a + w` on u32
// must stay below 2^32, which fails when a is near u32::MAX, even if a < lim. In u64, a < 2^32
// and w < 2^32 give a + w < 2^33: no overflow. Narrow back with `a as u32` where a < 2^32 is known.
fn r1_widen(a: u32, w: u32) -> (b: u64)
    ensures
        b == a + w,
{
    // ? let bad: u32 = a + w;
    a as u64 + w as u64
}

// R2 · a loop that needs a `requires` fact (here w > 0) restates it in the invariant: inside the
// loop the function's `requires` are not known (loop isolation, M037 R3). Without w > 0 the
// verifier cannot show that a + w is larger than a, so the `decreases` measure lim + w - a need
// not shrink. (W1 shows a bound below a that fails the same way.)
fn r2_restate(w: u32, lim: u32) -> (a: u64)
    requires
        w > 0,
    ensures
        a >= lim,
{
    let mut a: u64 = 0;
    while a < lim as u64
        invariant
            w > 0,  // ◀ R2
        decreases lim + w - a,
    {
        a = a + w as u64;
    }
    a
}

// R3 · `assert(0 * w == 0);` changes the CONTEXT. The solver reasons about a product of two
// variables only partly (its nonlinear arithmetic is heuristic): here, from v.len() == 0 it does
// not get v.len() * w == 0. It does simplify a product with the literal 0, and then
// v.len() == 0 makes the two products equal. An invariant such as `a == v.len() * w`, with v a new Vec, needs this
// before the loop. (A `let c = 0;` is replaced by the literal itself, so `c * w` needs no help.)
fn r3_zero(w: u32) -> (v: Vec<u64>)
    ensures
        v.len() * w == 0,
{
    let v: Vec<u64> = Vec::new();
    // ? assert(v.len() == 0);
    assert(0 * w == 0);  // ◀ R3
    v
}

// R4 · `lemma_mul_is_distributive_add_other_way(x, y, z);` changes the CONTEXT: afterwards
// (y + z) * x == y * x + z * x is known. When a count c goes up by one and a total goes up by w,
// an invariant `a == c * w` needs (c + 1) * w == c * w + w; the verifier does not split the
// product by itself.
proof fn r4_distrib(c: int, w: int)
    ensures
        (c + 1) * w == c * w + w,
{
    // ? assert((c + 1) * w == c * w + w);
    lemma_mul_is_distributive_add_other_way(w, c, 1);  // ◀ R4
}

// R5 · `lemma_fundamental_div_mod_converse(x, d, q, r);` (d != 0, 0 <= r < d, x == q * d + r)
// changes the CONTEXT: afterwards x / d == q and x % d == r are known. For a variable d the
// verifier does not compute (q * d + r) % d by itself.
proof fn r5_converse(q: int, r: int, d: int)
    requires
        d > 0,
        0 <= r < d,
    ensures
        (q * d + r) % d == r,
{
    // ? assert((q * d + r) % d == r);
    lemma_fundamental_div_mod_converse(q * d + r, d, q, r);  // ◀ R5
}

// R6 · `assert forall|k: int| P(k) implies Q(k) by { … }` changes the CONTEXT: inside the block k
// is arbitrary and P(k) is known; a lemma called there at k proves Q(k), and afterwards the whole
// forall is known. It is how one lemma call per element proves a forall postcondition.
proof fn r6_assert_forall(s: Seq<int>, w: int)
    requires
        w > 0,
        forall|k: int| 0 <= k < s.len() ==> s[k] == row_start(k, w),
    ensures
        forall|k: int| 0 <= k < s.len() ==> s[k] % w == 0,
{
    assert forall|k: int| 0 <= k < s.len() implies s[k] % w == 0 by {
        lemma_fundamental_div_mod_converse(s[k], w, k, 0);  // ◀ R6
    }
}

// R7 · `lemma_fundamental_div_mod(x, d);` (d != 0) changes the CONTEXT: afterwards
// x == d * (x / d) + x % d is known. For a variable d the verifier knows only 0 <= x % d < d by
// itself, not this link between `/` and `%`.
proof fn r7_identity(x: int, d: int)
    requires
        d > 0,
        x % d == 0,
    ensures
        x == d * (x / d),
{
    // ? assert(x == d * (x / d));
    lemma_fundamental_div_mod(x, d);  // ◀ R7
}

// R8 · `lemma_mul_is_commutative(x, y);` changes the CONTEXT: afterwards x * y == y * x is known.
// R7 writes the product d * (x / d), with the divisor first; a definition that writes the count
// first, such as row_start(r, w) = r * w, is a different term to the verifier until you turn it.
// Whether the solver relates the two orders by itself depends on the context; here it does not,
// even when asked directly (the second probe). The lemma works in every context.
proof fn r8_commute(x: int, d: int)
    requires
        d > 0,
        x % d == 0,
    ensures
        x == row_start(x / d, d),
{
    lemma_fundamental_div_mod(x, d);
    // ? assert(x == row_start(x / d, d));
    // ? assert(d * (x / d) == (x / d) * d);
    lemma_mul_is_commutative(d, x / d);  // ◀ R8
}

// R9 · `lemma_mul_strict_inequality_converse(x, y, z);` (x * z < y * z, z >= 0) changes the
// CONTEXT: afterwards x < y is known. It cancels a common factor from a strict inequality between
// products, which the verifier does not do by itself.
proof fn r9_cancel(x: int, y: int, z: int)
    requires
        x * z < y * z,
        z >= 0,
    ensures
        x < y,
{
    // ? assert(x < y);
    lemma_mul_strict_inequality_converse(x, y, z);  // ◀ R9
}

// R10 · to prove `s.contains(v)`, assert `s[k] == v` at an index k in range: that changes the
// CONTEXT. `s.contains(v)` means exists|k| 0 <= k < s.len() && s[k] == v, with trigger s[k];
// the verifier never guesses k, it tries only indices at which s[…] already appears.
proof fn r10_contains(s: Seq<int>, w: int)
    requires
        s.len() == 8,
        forall|k: int| 0 <= k < s.len() ==> s[k] == 2 * k + w,
    ensures
        s.contains(w + 6),
{
    // ? assert(s.contains(w + 6));
    assert(s[3] == w + 6);  // ◀ R10
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R4: count the rows of pitch w that start below byte lim. The start a of the
// next row steps by w in a u64 (R1); the invariant ties it to the count, a == c * w, which needs
// w > 0 restated (R2) and the split product in the body (R4). c starts as the literal 0, so no
// R3 step is needed here.
fn w1_rows_below(w: u32, lim: u32) -> (c: u64)
    requires
        w > 0,
    ensures
        c * w >= lim,
{
    let mut a: u64 = 0;
    let mut c: u64 = 0;
    while a < lim as u64
        invariant
            w > 0,  // ◀ W1
            a == c * w,
            c <= a,
        decreases lim + w - a,
    {
        proof { lemma_mul_is_distributive_add_other_way(w as int, c as int, 1); }  // ◀ W1
        a = a + w as u64;
        c = c + 1;
    }
    c
}

// W2 · R7 + R8 + R9 + R10: a byte x that starts a row (x % w == 0) and lies below row s.len() is
// in a list s of the row starts. Its index is the row x / w: the identity (R7) turned round to
// row_start's order (R8) shows s[x / w] == x; cancelling w from x < s.len() * w shows the index
// is in range (R9); then the index assert proves contains (R10).
proof fn w2_row_in_list(s: Seq<int>, x: int, w: int)
    requires
        w > 0,
        0 <= x < s.len() * w,
        x % w == 0,
        forall|k: int| 0 <= k < s.len() ==> s[k] == row_start(k, w),
    ensures
        s.contains(x),
{
    lemma_fundamental_div_mod(x, w);  // ◀ W2
    // ? assert(x / w * w < s.len() * w);
    lemma_mul_is_commutative(w, x / w);  // ◀ W2
    lemma_mul_strict_inequality_converse(x / w, s.len() as int, w);  // ◀ W2
    assert(s[x / w] == x);  // ◀ W2
}

} // verus!
