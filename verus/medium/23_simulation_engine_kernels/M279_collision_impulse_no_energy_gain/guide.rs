/* Guide for M279 (Collision impulse never creates energy).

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
  - From a terminal: `tools/check-file verus/medium/23_simulation_engine_kernels/M279_collision_impulse_no_energy_gain/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M279` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a sensor gain, one spring).
Assumed: Verus basics (fn, requires/ensures, i64, spec fn, proof fn, int arithmetic in spec code).
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_div_multiples_vanish, lemma_fundamental_div_mod};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A sensor reading x with the gain g / h, where 0 <= g <= h: the scaled reading, rounded down.
spec fn scaled(x: int, g: int, h: int) -> int {
    (g * x) / h
}

// The energy (times 2) of a spring of stiffness k that is stretched by x.
spec fn stretch(x: int, k: int) -> int {
    x * x * k
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (nonlinear_arith) requires A;` changes the CONTEXT: F is known afterwards. The
// verifier does not multiply bounds by itself, so the range of a product of two variables is unknown.
// This assert calls a solver that does. It sees ONLY A: list every fact it needs.
fn r1_product(n: i64, x: i64) -> (w: i64)
    requires
        0 <= n <= 1000,
        -5000 <= x <= 5000,
    ensures
        w == n * x,
{
    // ? assert(-5_000_000 <= n * x <= 5_000_000);
    // ? assert(-5_000_000 <= n * x <= 5_000_000) by (nonlinear_arith);
    assert(-5_000_000 <= n * x <= 5_000_000) by (nonlinear_arith) requires 0 <= n <= 1000, -5000 <= x <= 5000;  // ◀ R1
    n * x
}

// R2 · `a as i128 * b as i128` changes the GOAL: the product must fit in i128, not in i64. A bound is
// still needed (R1), it may just be larger. Exec `/` on signed integers rounds toward zero, spec `/`
// rounds down: they agree when both sides are >= 0 (and the divisor is not 0).
fn r2_wide(a: i64, b: i64, c: i64) -> (q: i128)
    requires
        0 <= a <= 0x100_0000_0000,
        0 <= b <= 0x100_0000_0000,
        c >= 1,
    ensures
        q == (a * b) / (c as int),
{
    assert(0 <= a * b <= 0x100_0000_0000 * 0x100_0000_0000) by (nonlinear_arith) requires 0 <= a <= 0x100_0000_0000, 0 <= b <= 0x100_0000_0000;  // ◀ R2
    // ? let bad = a * b;
    (a as i128 * b as i128) / c as i128
}

fn r2_divide(n: i128, c: i128) -> (q: i128)
    requires
        n >= 0,  // ◀ R2
        c >= 1,
    ensures
        q == n as int / c as int,
{
    n / c
}

// R3 · `lemma_fundamental_div_mod(n, q);` changes the CONTEXT: n == q * (n / q) + n % q. For a literal
// divisor the verifier knows this. For a variable q it knows only 0 <= n % q < q, so nothing links
// the quotient n / q back to n. The lemma requires q != 0.
proof fn r3_quotient(n: int, q: int)
    requires
        q > 0,
    ensures
        q * (n / q) <= n,
{
    // ? assert(0 <= n % q);
    lemma_fundamental_div_mod(n, q);  // ◀ R3
}

// R4 · cancelling a positive factor changes the CONTEXT: from c * a <= c * b with c >= 1 to a <= b. For the
// verifier the two products are just two numbers, so this is a job for nonlinear_arith too.
proof fn r4_cancel(a: int, b: int, c: int)
    requires
        c >= 1,
        c * a <= c * b,
    ensures
        a <= b,
{
    assert(a <= b) by (nonlinear_arith) requires c * a <= c * b, c >= 1;  // ◀ R4
}

// R5 · splitting an identity changes the GOAL LIST: several small goals instead of a large one. The solver
// multiplies out by trial, so with three factors and many terms its time is unpredictable. The identity
// below in ONE step passed here after 20 to 45 seconds, but in a file of its own it was still running after
// nine minutes. In two steps it takes under a second.
// Two boxes stand on each other, of heights c and d, on a base a by b whose sides both grow by h. First the
// base alone, then the base times the total height.
proof fn r5_split(a: int, b: int, c: int, d: int, h: int)
    ensures
        (a + h) * (b + h) * (c + d) == a * b * c + a * b * d + h * ((a + b + h) * (c + d)),
{
    // ? assert((a + h) * (b + h) == a * b + h * (a + b + h));
    assert((a + h) * (b + h) == a * b + h * (a + b + h)) by (nonlinear_arith);  // ◀ R5
    assert((a * b + h * (a + b + h)) * (c + d) == a * b * c + a * b * d + h * ((a + b + h) * (c + d))) by (nonlinear_arith);  // ◀ R5
}

// R6 · the sign of a product changes the CONTEXT: a factor >= 0 times a factor <= 0 is <= 0. Write the
// difference you want to bound as such a product first; its sign is then one small step.
proof fn r6_sign(h: int, a: int, b: int)
    requires
        h >= 0,
        a <= b,
    ensures
        h * a - h * b <= 0,
{
    // ? assert(h * (a - b) <= 0);
    assert(h * a - h * b <= 0) by (nonlinear_arith) requires h >= 0, a <= b;  // ◀ R6
}

// R7 · `lemma_div_multiples_vanish(x, q);` changes the CONTEXT: (q * x) / q == x. It requires q > 0. The
// numerator must be q * x, divisor first: when it is written in another order, regroup it before.
proof fn r7_exact(x: int, a: int, b: int)
    requires
        a * b > 0,
    ensures
        ((a * x) * b) / (a * b) == x,
{
    assert((a * x) * b == (a * b) * x) by (nonlinear_arith);  // ◀ R7
    lemma_div_multiples_vanish(x, a * b);  // ◀ R7
}

// R8 · a lemma call inside `if c { … }` changes the CONTEXT: c is known at the call, so a `requires` that
// holds only in this case can be proved. After the block the verifier knows c ==> (the ensures).
fn r8_only_if(x: i64, q: i64)
    requires
        q >= 0,
    ensures
        q > 0 ==> (q * x) / (q as int) == x,
{
    // ? proof { lemma_div_multiples_vanish(x as int, q as int); }
    proof {
        if q > 0 {
            lemma_div_multiples_vanish(x as int, q as int);  // ◀ R8
        }
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4: a gain of at most 1 does not make a positive reading larger.
//   bound the numerator (R1); connect the quotient to it (R3): h * q <= g * x <= h * x; cancel h (R4).
proof fn w1_gain(x: int, g: int, h: int)
    requires
        x > 0,
        0 <= g <= h,
        h >= 1,
    ensures
        0 <= scaled(x, g, h),
        scaled(x, g, h) <= x,
{
    let q = scaled(x, g, h);
    assert(0 <= g * x <= h * x) by (nonlinear_arith) requires 0 <= g <= h, x > 0;  // ◀ W1
    lemma_fundamental_div_mod(g * x, h);  // ◀ W1
    assert(h * q <= h * x);  // from the two lines above; needed by the `requires` of the next one
    assert(q <= x) by (nonlinear_arith) requires h * q <= h * x, h >= 1;  // ◀ W1
}

// W2 · R5 + R6: a spring relaxed by h, but not beyond its mirror image (h <= 2 * x), loses energy.
//   first the identity: new energy == old energy + h * (…); then the sign of h * (…).
proof fn w2_relax(x: int, h: int, k: int)
    requires
        k >= 0,
        0 <= h <= 2 * x,
    ensures
        stretch(x - h, k) <= stretch(x, k),
{
    assert((x - h) * (x - h) * k == x * x * k + h * (k * (h - 2 * x))) by (nonlinear_arith);  // ◀ W2
    // ? assert(stretch(x - h, k) - stretch(x, k) == h * (k * (h - 2 * x)));
    assert(h * (k * (h - 2 * x)) <= 0) by (nonlinear_arith) requires 0 <= h <= 2 * x, k >= 0;  // ◀ W2
}

// W3 · R1 + R2 + W1 in exec code: subtract the scaled reading from x. The early return leaves x > 0 for the
//   rest. The lemma bounds the quotient, so that the cast back to i64 keeps its value.
fn w3_subtract(x: i64, g: i64, h: i64) -> (r: i64)
    requires
        -0x100_0000_0000 <= x <= 0x100_0000_0000,
        0 <= g <= h,
        1 <= h <= 0x100_0000_0000,
    ensures
        x > 0 ==> r == x - scaled(x as int, g as int, h as int),
        x <= 0 ==> r == x,
{
    if x <= 0 {
        return x;
    }
    assert(0 <= g * x <= 0x100_0000_0000 * 0x100_0000_0000) by (nonlinear_arith) requires 0 <= g <= 0x100_0000_0000, 0 < x <= 0x100_0000_0000;  // ◀ W3
    let q = (g as i128 * x as i128) / h as i128;
    // ? assert(q <= x);
    proof { w1_gain(x as int, g as int, h as int); }  // ◀ W3
    x - q as i64
}

} // verus!
