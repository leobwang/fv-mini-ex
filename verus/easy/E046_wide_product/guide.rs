/* Guide for E046 (Wide product).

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
  - From a terminal: `tools/check-file verus/easy/E046_wide_product/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E046` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no product of two u64 or i64).
Assumed: Verus basics (exec fn, requires/ensures, u32/u64/i64, assert), and E016 (an
`assert(F) by (nonlinear_arith) requires A;` bounds a product before it is computed).
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · `u128` / `i128` and the widening casts `x as u128` / `x as i128` change the GOAL. Exec
// arithmetic on them must stay in range, as for every machine integer: u128 holds 0 .. 2^128 - 1,
// i128 holds -2^127 .. 2^127 - 1. Casting a u64 or i64 up keeps its value (no check). A sum or a
// difference of widened 64-bit values fits by linear reasoning alone; a product of two of them
// fits too, but the solver cannot multiply bounds, so it reports an overflow (R2 fixes that).
fn r1_spread(a: u64, b: u64) -> (d: i128)
    ensures
        d == a - b,
{
    // ? let bad: u64 = a - b;
    // ? let bad: u128 = (a as u128) - (b as u128);
    // ? let bad: i128 = (a as i128) * (b as i128);
    (a as i128) - (b as i128)
}

// R2 · `assert(F) by (nonlinear_arith)` on widened values changes the GOAL: F is proved by the
// nonlinear prover, which sees ONLY its own `requires` and the type of each variable in F. After
// `let x = a as u128;` the type of x says x < 2^128, which bounds nothing useful: restate the u64
// bound in `requires`, or state F on the u64 variable itself. Afterwards F is known, and it covers
// the overflow goal of the 128-bit multiplication.
fn r2_square(a: u64) -> (r: u128)
    ensures
        r == a * a,
{
    let x = a as u128;
    // ? assert(x * x <= u128::MAX) by (nonlinear_arith);
    // ? assert(a * a <= u128::MAX) by (nonlinear_arith);
    assert(x * x <= u128::MAX) by (nonlinear_arith) requires x <= u64::MAX;  // ◀ R2
    x * x
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 for a signed result: p * q + c with p, q, c: i64, in i128. Two exec operations, so
// two overflow goals; the bound on p * q must leave room for the `+ c`. The i128 range itself is
// not enough (p * q could sit at its top, then + c overflows). The tight bound: the product of two
// i64 lies between i64::MIN * i64::MAX and i64::MIN * i64::MIN = 2^126. The top is MIN * MIN, not
// MAX * MAX, because the i64 range reaches one further below zero than above it.
fn w1_affine(p: i64, q: i64, c: i64) -> (r: i128)
    ensures
        r == p * q + c,
{
    // ? assert(p * q <= i64::MAX * i64::MAX) by (nonlinear_arith);
    assert(i64::MIN * i64::MAX <= p * q <= i64::MIN * i64::MIN) by (nonlinear_arith);  // ◀ W1
    (p as i128) * (q as i128) + (c as i128)
}

} // verus!
