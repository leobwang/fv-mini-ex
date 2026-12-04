/* Guide for M191 (Paged KV slot address).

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
  - From a terminal: `tools/check-file verus/medium/16_ml_llm_systems/M191_kv_slot_address/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M191` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a row-major grid, no block table).
Assumed: Verus basics (fn, requires/ensures, u32/u64, Vec and v@, spec fn, proof fn, if/else), and
that for a divisor d >= 1 the verifier knows 0 <= x % d < d by itself.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A grid of h rows and w columns stored row-major in one flat sequence: cell (r, c) is entry
// r * w + c, and flat entry k is cell (k / w, k % w). Below, w is a variable, never a literal.

// ==== Part R ==================================================================================

// R1 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL: F is proved with nonlinear
// reasoning (products, and `/` by a variable) from A alone, and afterwards F is known. The
// function's `requires` are NOT visible inside: restate in A what F needs. F and A may use exec
// variables (u32) and sequence entries (s[i]): each counts as a number in its type's range.
proof fn r1_row_in_range(k: int, w: int, h: int)
    requires
        w >= 1,
        0 <= k < h * w,
    ensures
        k / w < h,
{
    // ? assert(k / w < h);
    // ? assert(k / w < h) by (nonlinear_arith);
    assert(k / w < h) by (nonlinear_arith) requires w >= 1, 0 <= k < h * w;  // ◀ R1
}

// R2 · an exec product of two variables adds an OVERFLOW goal that bounds on the factors do not
// prove: the verifier does not multiply bounds. A nonlinear assert that bounds the product by a
// LITERAL closes it. (A bound by another product, `< n * m`, does not: n * m is unbounded too.)
fn r2_area(w: u32, h: u32) -> (a: u64)
    requires
        w <= 1024,
        h <= 65536,
    ensures
        a == w * h,
{
    let w64 = w as u64;
    // ? assert(w64 * h <= 0x400_0000);
    assert(w64 * h <= 0x400_0000) by (nonlinear_arith) requires w64 == w, w <= 1024, h <= 65536;  // ◀ R2
    w64 * (h as u64)
}

// R3 · `lemma_fundamental_div_mod(x, d)` changes the CONTEXT: afterwards x == d * (x / d) + x % d
// is known. With a variable d the verifier knows bounds on x / d and x % d, but not this link
// between them, so two numbers with the same quotient and remainder are not known to be equal.
proof fn r3_same_cell(x: int, y: int, d: int)
    requires
        d >= 1,
        x / d == y / d,
        x % d == y % d,
    ensures
        x == y,
{
    // ? assert(x == d * (x / d) + x % d);
    // ? assert(0 <= x % d < d);
    lemma_fundamental_div_mod(x, d);  // ◀ R3
    lemma_fundamental_div_mod(y, d);  // ◀ R3
}

// R4 · `s.no_duplicates()` is an open spec fn: forall i, j in 0..s.len() with i != j, s[i] != s[j].
// As a `requires` it changes the CONTEXT: s[i] != s[j] is known for distinct indices, but only for
// indices known to be IN RANGE. Nothing has to be called: the forall fires on s[i] and s[j].
proof fn r4_distinct(s: Seq<u32>, i: int, j: int)
    requires
        s.no_duplicates(),  // ◀ R4
        0 <= i < s.len(),  // ◀ R4
        0 <= j < s.len(),
        i != j,
    ensures
        s[i] != s[j],
{
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: read cell (r, c) of a flat grid. The index r * w + c must not overflow (R2) and
// must be < grid.len() == h * w (R1): one nonlinear assert gives both, bounded by a literal.
fn w1_cell(grid: &Vec<u32>, w: u32, h: u32, r: u32, c: u32) -> (v: u32)
    requires
        1 <= w <= 1024,
        h <= 1024,
        grid.len() == h * w,
        r < h,
        c < w,
    ensures
        v == grid[r * w + c],
{
    assert(r * w + c < h * w <= 0x10_0000) by (nonlinear_arith) requires r < h, c < w, h <= 1024, w <= 1024;  // ◀ W1
    grid[(r as usize) * (w as usize) + (c as usize)]
}

// W2 · if/else + R1: two different cells have different flat indices. Split on the rows: in the
// same row the columns differ, which the verifier sees (r * w is the same term on both sides); in
// different rows, the rows' index ranges [r * w, r * w + w) are disjoint, which is nonlinear and
// needs r1 != r2, known only in that branch.
proof fn w2_cells_distinct(r1: int, c1: int, r2: int, c2: int, w: int)
    requires
        0 <= c1 < w,
        0 <= c2 < w,
        r1 != r2 || c1 != c2,
    ensures
        r1 * w + c1 != r2 * w + c2,
{
    if r1 != r2 {
        // ? assert(r1 * w + c1 != r2 * w + c2) by (nonlinear_arith) requires 0 <= c1 < w, 0 <= c2 < w;
        assert(r1 * w + c1 != r2 * w + c2) by (nonlinear_arith) requires r1 != r2, 0 <= c1 < w, 0 <= c2 < w;  // ◀ W2
    }
}

} // verus!
