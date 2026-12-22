/* Guide for M269 (World point to voxel index with floor semantics).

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
  - From a terminal: `tools/check-file verus/medium/22_robot_control_software/M269_world_point_to_voxel_index/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M269` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (packing items into boxes, and
lockers in rows).
Assumed: Verus basics (fn, requires/ensures, i32/u32/usize, Option, proof fn, `proof { … }` blocks,
int arithmetic in spec code).
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{
    lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_multiply_divide_lt,
};

verus! {

// ==== Part R ==================================================================================

// R1 · exec `/` on a signed type rounds toward zero; the spec's `/` by a positive number rounds
// down (floor). They agree for x >= 0. So `ensures q == x as int / d as int` puts a floor in the
// GOAL, and exec x / d meets it only when the CONTEXT has x >= 0.
fn r1_div(x: i32, d: i32) -> (q: i32)
    requires
        d > 0,
        x >= 0,  // ◀ R1
    ensures
        q == x as int / d as int,
{
    // ? let e = -7i32 / 2; assert(e == -3);
    // ? assert(-7int / 2 == -4);
    x / d
}

// R2 · what a negative x gives. Exec x / d and x % d are the quotient and remainder of -x, both
// negated. That puts them in the CONTEXT as spec terms in -x, so the remainder is not positive.
fn r2_negative(x: i32, d: i32) -> (r: i32)
    requires
        d > 0,
        x < 0,  // ◀ R2
    ensures
        -d < r <= 0,
{
    let q = x / d;
    let r = x % d;
    // ? assert(q == -((-x) / d as int) && r == -((-x) % d as int));
    // ? assert(r == x as int % d as int);
    // ? assert(x == d * q + r);
    r
}

// R3 · `lemma_fundamental_div_mod(x, d);` changes the CONTEXT: x == d * (x / d) + x % d becomes
// known. For a variable d the verifier knows 0 <= x % d < d, but not this equation.
fn r3_equation(x: u32, d: u32)
    requires
        d > 0,
{
    let q = x / d;
    let r = x % d;
    // ? assert(r < d);
    proof { lemma_fundamental_div_mod(x as int, d as int); }  // ◀ R3
    assert(x == d * q + r);
}

// R4 · `lemma_fundamental_div_mod_converse(x, d, q, r);` goes the other way. Its `requires`
// 0 <= r < d and x == q * d + r are added to the GOAL LIST; then x / d == q and x % d == r are in
// the CONTEXT. This is how you prove that a value you computed yourself is the spec's x / d. The
// numbers are ints, and x and q may be negative.
proof fn r4_converse(q: int, d: int)
    requires
        5 <= d,
    ensures
        (q * d + 4) / d == q,
{
    // ? lemma_fundamental_div_mod_converse(q * d + 4, d, q, d + 4);
    lemma_fundamental_div_mod_converse(q * d + 4, d, q, 4);  // ◀ R4
}

// R5 · `assert(P) by (nonlinear_arith) requires A, B;` adds two kinds of goals to the GOAL LIST: A
// and B from the current context, and P from A and B ALONE. Then P is in the CONTEXT. Bounds on two
// factors do not bound their product by themselves, so an exec `*` needs this.
fn r5_product(w: usize, h: usize) -> (a: usize)
    requires
        w <= 1000,
        h <= 1000,
    ensures
        a == w * h,
{
    // ? assert(w * h <= 1000 * 1000) by (nonlinear_arith);
    // ? assert(w * h <= 900 * 900) by (nonlinear_arith) requires 0 <= w <= 900, 0 <= h <= 900;
    assert(w * h <= 1000 * 1000) by (nonlinear_arith) requires 0 <= w <= 1000, 0 <= h <= 1000;  // ◀ R5
    w * h
}

// R6 · `lemma_multiply_divide_lt(n, d, m);` changes the CONTEXT: n / d < m becomes known. Its
// `requires` 0 < d and n < d * m are added to the GOAL LIST. For a variable d the verifier does not
// find this bound by itself, because it does not cancel the factor d.
proof fn r6_quotient(n: int, d: int, m: int)
    requires
        0 < d,
        n < d * m,
    ensures
        n / d < m,
{
    // ? assert(n / d < m);
    // ? lemma_multiply_divide_lt(n, d, m - 1);
    lemma_multiply_divide_lt(n, d, m);  // ◀ R6
}

// R7 · `k as usize` of an i32 is k only when k >= 0. An early return for negative k puts k >= 0 in
// the CONTEXT of the lines after it, and adds "None is right here" to the GOAL LIST.
fn r7_slot(k: i32, n: usize) -> (r: Option<usize>)
    ensures
        match r {
            Some(u) => u == k && k < n,
            None => !(0 <= k < n),
        },
{
    if k < 0 { return None; }  // ◀ R7
    let u = k as usize;
    // ? assert(u == k);
    if u < n { Some(u) } else { None }
}

// ==== Part W ==================================================================================

// W1 · R3 + R4 + R5: how many boxes of d items hold n items. The spec's quotient (n + d - 1) / d is
// not the one the code computes, so: the equation for the code's quotient (R3), a remainder for the
// spec's quotient, shown to lie in 0 .. d (R5), and the converse lemma (R4).
fn w1_boxes(n: u32, d: u32) -> (c: u32)
    requires
        0 < d,
        n <= 1000,
    ensures
        c == (n + d - 1) / d as int,
{
    let q = n / d;
    let r = n % d;
    let c = if r == 0 { q } else { q + 1 };
    proof {
        lemma_fundamental_div_mod(n as int, d as int);  // ◀ W1
        assert(n == d * q + r);
        let s = n + d - 1 - c * d;
        // ? assert(0 <= s < d);
        assert(0 <= s < d) by (nonlinear_arith)
            requires
                n == d * q + r,
                0 <= r < d,
                c == if r == 0 { q as int } else { q + 1 },
                s == n + d - 1 - c * d,
        ;
        // ? assert(c == (n + d - 1) / d as int);
        lemma_fundamental_div_mod_converse(n + d - 1, d as int, c as int, s);  // ◀ W1
    }
    c
}

// W2 · R3 + R6: locker i stands in a wall of h rows with w lockers each. Its row is i / w and its
// column i % w. The equation (R3) gives the sum, and the bound on a quotient gives row < h (R6).
fn w2_locker(i: usize, w: usize, h: usize) -> (rc: (usize, usize))
    requires
        w > 0,
        i < w * h,
    ensures
        rc.0 < h,
        rc.1 < w,
        rc.1 + w * rc.0 == i,
{
    let row = i / w;
    proof {
        // ? assert(row < h);
        lemma_fundamental_div_mod(i as int, w as int);  // ◀ W2
        lemma_multiply_divide_lt(i as int, w as int, h as int);  // ◀ W2
    }
    (row, i % w)
}

} // verus!
