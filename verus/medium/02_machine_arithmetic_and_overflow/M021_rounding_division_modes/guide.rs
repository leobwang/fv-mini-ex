/* Guide for M021 (Ceiling and round-half-even division).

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
  - From a terminal: `tools/check-file verus/medium/02_machine_arithmetic_and_overflow/M021_rounding_division_modes/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M021` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no ceiling, no rounding to
nearest).
Assumed: Verus basics (fn, requires/ensures, u64, `as int`, spec fn, proof fn); spec `/` and `%`
on int (for b > 0: 0 <= a % b < b); E030 (lemma_fundamental_div_mod in a `proof { }` block);
M019 (`assert … by (nonlinear_arith) requires …`). R1 and R2 recall those two.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

// ==== Part R ==================================================================================

// R1 · `lemma_fundamental_div_mod(x, d)` (vstd, requires d != 0) changes the CONTEXT: afterwards
// x == d * (x / d) + x % d is known. For exec `x / d` and `x % d` with a variable d, Verus knows
// by itself only bounds on each one (x % d < d, x / d <= x), not how they combine with d into x.
fn r1_round_down(x: u64, d: u64) -> (r: u64)
    requires
        d > 0,
    ensures
        r <= x,
        x < r + d,
{
    let q = x / d;
    // ? assert(x % d < d);
    // ? assert(q <= x);
    // ? assert(x == d * q + x % d);
    proof {
        lemma_fundamental_div_mod(x as int, d as int);  // ◀ R1
    }
    // ? assert(d * q <= x);
    // ? assert(q * d <= x);
    d * q
}

// R2 · `assert(F) by (nonlinear_arith) requires A, B;` changes the GOAL: prove F from A and B
// alone, with reasoning about products that Verus does not do otherwise. The block sees nothing
// else, so every fact it needs (the div-mod equation, a sign) goes in its `requires`, where each
// becomes a goal at this point. Here 2 * q <= x shows that q + 1 cannot overflow.
fn r2_quotient_plus_one(x: u64, d: u64) -> (r: u64)
    requires
        d >= 2,
    ensures
        r == x / d + 1,
{
    let q = x / d;
    let m = x % d;
    proof {
        lemma_fundamental_div_mod(x as int, d as int);
    }
    // ? assert(2 * q <= x);
    // ? assert(2 * q <= x) by (nonlinear_arith);
    assert(2 * q <= x) by (nonlinear_arith) requires x == d * q + m, d >= 2;  // ◀ R2
    q + 1
}

// R3 · `assert((x + 1) * y == x * y + y) by (nonlinear_arith);` changes the CONTEXT: Verus does not
// multiply out a product of a sum by itself. Once the identity is known, a fact about x * y
// carries over to (x + 1) * y by plain linear reasoning.
proof fn r3_multiply_out(x: int, y: int, z: int)
    requires
        z == x * y,
    ensures
        (x + 1) * y == z + y,
{
    // ? assert((x + 1) * y == x * y + y);
    assert((x + 1) * y == x * y + y) by (nonlinear_arith);  // ◀ R3
}

// R4 · comparing m with d - m instead of 2 * m with d changes the GOAL LIST: exec `2 * m` adds the
// overflow goal 2 * m < 2^64, false for m >= 2^63; `d - m` adds only the underflow goal m <= d,
// which `m < d` gives (for m = x % d Verus knows it by itself). Both tests mean the same.
fn r4_upper_half(m: u64, d: u64) -> (r: bool)
    requires
        m < d,  // ◀ R4
    ensures
        r == (2 * m > d),
{
    // ? let bad: bool = 2 * m > d;
    m > d - m
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: the least r with r * d > x (the next multiple of d strictly above x), for
// d >= 2. It is x / d + 1 always; the ensures characterize it without `/`.
fn w1_strictly_above(x: u64, d: u64) -> (r: u64)
    requires
        d >= 2,
    ensures
        x < r * d,
        r * d <= x + d,
{
    let q = x / d;
    let m = x % d;
    proof {
        lemma_fundamental_div_mod(x as int, d as int);
    }
    assert(2 * q <= x) by (nonlinear_arith) requires x == d * q + m, d >= 2;  // ◀ W1
    assert((q + 1) * d == q * d + d) by (nonlinear_arith);  // ◀ W1
    q + 1
}

// W2 · R1 + R3 + R4: the two gaps from x to the multiples of d around it. x % d is the gap down
// to (x / d) * d, and d - x % d the gap up to (x / d + 1) * d; d - m cannot underflow (R4).
fn w2_gaps(x: u64, d: u64) -> (r: (u64, u64))
    requires
        d > 0,
    ensures
        r.0 == x - (x / d) * d,
        r.1 == (x / d + 1) * d - x,
{
    let q = x / d;
    let m = x % d;
    proof {
        lemma_fundamental_div_mod(x as int, d as int);  // ◀ W2
    }
    assert((q + 1) * d == q * d + d) by (nonlinear_arith);  // ◀ W2
    (m, d - m)
}

} // verus!
