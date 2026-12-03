/* Guide for M022 (Euclidean division for i64).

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
  - From a terminal: `tools/check-file verus/medium/02_machine_arithmetic_and_overflow/M022_euclidean_division_i64/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M022` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (i32 and u32).
Part W: entries combined, on objects that are not the exercise's (a quotient alone, by an
unsigned divisor; a nonnegative dividend only; no Option).
Assumed: Verus basics (fn, requires/ensures, i32/u32, `as int`, spec fn, proof fn); E081 (the
magnitude of a signed value as `(-(x + 1)) as u32 + 1`); M021 (lemma_fundamental_div_mod and
`assert … by (nonlinear_arith) requires …`). R2 and R3 recall M021's two.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries work on i32 and u32 words, and on ints.

// ==== Part R ==================================================================================

// R1 · exec `/` and `%` on a signed type change the GOAL LIST: `x / d` adds the goal
// d != 0 && !(x == i32::MIN && d == -1). The quotient i32::MIN / -1 == 2^31 does not fit in i32.
// After the division the CONTEXT gains almost nothing: exec signed division rounds toward zero,
// and Verus links q to spec `x / d` only for x >= 0 and d > 0. For a negative d it does not even
// know the sign of q.
fn r1_signed_div(x: i32, d: i32)
    requires
        d != 0,
        !(x == i32::MIN && d == -1),  // ◀ R1
{
    let q = x / d;
    // ? assert(d > 0 && x >= 0 ==> q == x / d);
    // ? assert(d < 0 && x >= 0 ==> q <= 0);
    // ? assert(d > 0 ==> x == d * q + x % d);
}

// R2 · `lemma_fundamental_div_mod(x as int, d as int)` (vstd, requires d != 0) changes the CONTEXT:
// afterwards x == d * (x / d) + x % d is known. On unsigned words Verus knows by itself only
// bounds on each part (x % d < d, x / d <= x), not how they add up to x.
fn r2_split(x: u32, d: u32) -> (r: (u32, u32))
    requires
        d > 0,
    ensures
        x == d * r.0 + r.1,
        r.1 < d,
{
    let q = x / d;
    let m = x % d;
    // ? assert(x == d * q + m);
    proof {
        lemma_fundamental_div_mod(x as int, d as int);  // ◀ R2
    }
    (q, m)
}

// R3 · a negative x, written as x == -x1 - 1 with x1 >= 0. When x1 == d * q1 + r1 with
// 0 <= r1 < d, then x == d * (-q1 - 1) + (d - 1 - r1), and 0 <= d - 1 - r1 < d again. The step
// `assert(d * (-q1 - 1) == -(d * q1) - d) by (nonlinear_arith);` changes the CONTEXT: Verus does
// not multiply out a product with a sum by itself. After it the rest is linear.
proof fn r3_shift(x: int, d: int, q1: int, r1: int)
    requires
        -x - 1 == d * q1 + r1,
    ensures
        x == d * (-q1 - 1) + (d - 1 - r1),
{
    // ? assert(d * (-q1 - 1) == -(d * q1) - d);
    assert(d * (-q1 - 1) == -(d * q1) - d) by (nonlinear_arith);  // ◀ R3
}

// R4 · building a negative i32 from a u32 changes the GOAL LIST. `q1 as i32` is exact only where
// q1 <= i32::MAX is known (otherwise its value is unknown, as in E081). `-(q1 as i32) - 1` then
// reaches i32::MIN with no overflow, while `-((q1 + 1) as i32)` casts 2^31 when q1 == i32::MAX.
// Verus knows q1 = x1 / d <= x1 by itself, so a bound on x1 is enough.
fn r4_neg_minus_one(x1: u32, d: u32) -> (q: i32)
    requires
        x1 <= 0x7FFF_FFFF,  // ◀ R4
        d > 0,
    ensures
        q == -(x1 / d) - 1,
{
    let q1 = x1 / d;
    // ? assert(q1 <= x1);
    // ? let bad: i32 = -((q1 + 1) as i32);
    -(q1 as i32) - 1
}

// R5 · flipping the sign of a quotient, for a divisor -e with e > 0. Two facts about products,
// each one `nonlinear_arith` step. `-q` adds the overflow goal q != i32::MIN, which follows from
// x == e * q only with the range of x: for e >= 2, e * i32::MIN is below i32::MIN, and for e == 1
// we need x != i32::MIN. Then (-e) * (-q) == e * q carries the equation over to -e.
fn r5_flip(x: i32, e: u32, q: i32) -> (p: i32)
    requires
        e >= 1,
        x == e * q,
        e >= 2 || x != i32::MIN,
    ensures
        x == -e * p,
{
    assert(q > i32::MIN) by (nonlinear_arith) requires x == e * q, e >= 1, e >= 2 || x != i32::MIN;  // ◀ R5
    assert(-e * (-q) == e * q) by (nonlinear_arith);  // ◀ R5
    -q
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: the floor of x / d for any x: i32 and d: u32 > 0, as the q with
// d * q <= x < d * q + d. For x < 0 divide x1 = -(x + 1) instead, then shift (R3).
fn w1_floor_div(x: i32, d: u32) -> (q: i32)
    requires
        d > 0,
    ensures
        d * q <= x,
        x < d * q + d,
{
    if x >= 0 {
        let x0 = x as u32;
        proof {
            lemma_fundamental_div_mod(x0 as int, d as int);  // ◀ W1
        }
        (x0 / d) as i32
    } else {
        let x1 = (-(x + 1)) as u32;
        let q1 = x1 / d;
        proof {
            lemma_fundamental_div_mod(x1 as int, d as int);  // ◀ W1
        }
        assert(d * (-q1 - 1) == -(d * q1) - d) by (nonlinear_arith);  // ◀ W1
        -(q1 as i32) - 1
    }
}

// W2 · E081 + R2 + R5: x >= 0 divided by a negative d: i32, as (q, m) with x == d * q + m and
// 0 <= m < -d. Divide by the magnitude ud (E081), then flip the quotient (R5; here q >= 0, so
// -q cannot overflow).
fn w2_by_negative(x: i32, d: i32) -> (r: (i32, i32))
    requires
        x >= 0,
        d < 0,
    ensures
        x == d * r.0 + r.1,
        0 <= r.1 < -d,
{
    let ux = x as u32;
    let ud = (-(d + 1)) as u32 + 1;
    let uq = ux / ud;
    let um = ux % ud;
    proof {
        lemma_fundamental_div_mod(ux as int, ud as int);  // ◀ W2
    }
    let q = uq as i32;
    assert(d * (-q) == ud * q) by (nonlinear_arith) requires d == -ud;  // ◀ W2
    (-q, um as i32)
}

} // verus!
