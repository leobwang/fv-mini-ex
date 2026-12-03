// E046 | Wide product | 1-2 min | u128, i128, widening casts, by (nonlinear_arith)
// GOAL
//   Multiply two 64-bit integers exactly: u64 * u64 into a u128, and i64 * i64 into an i128.
//   The product can need up to 128 bits, so it is computed on widened operands; convince Verus that
//   the 128-bit multiplication cannot overflow. In `ensures`, a * b is the exact integer product.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · mul_wide
  1. Widen both factors to u128 with `as u128`, and multiply the widened values.                R1
  2. Before the multiplication, one `assert(...) by (nonlinear_arith)` that the product is at
     most u128::MAX. State it on a and b (the prover knows they are u64), or on the widened
     values with `requires` restating the u64 bounds.                                           R2
  Checkpoints. Without step 2: "possible arithmetic underflow/overflow" on the multiplication.
  With the assert written on the widened values and no `requires`: "assertion failed".
*/
// BEGIN SPEC
fn mul_wide(a: u64, b: u64) -> (r: u128)
    ensures r == a * b,
// END SPEC
{
    // WHY: the prover knows a and b are u64; on u128 copies it would need `requires` bounds.
    assert(a * b <= u128::MAX) by (nonlinear_arith);
    (a as u128) * (b as u128)
}

/* SKELETON · mul_wide_signed
  1. Widen both factors to i128 with `as i128`, and multiply the widened values.                R1
  2. The same assert as in mul_wide, but i128 has a lower end too: bound the product on both
     sides, i128::MIN <= … <= i128::MAX.                                                        R2
  Checkpoints. Without step 2: "possible arithmetic underflow/overflow" on the multiplication,
  with both ends of the i128 range marked ✘. With only the upper bound: the same error, with
  the lower end marked ✘.
*/
// BEGIN SPEC
fn mul_wide_signed(a: i64, b: i64) -> (r: i128)
    ensures r == a * b,
// END SPEC
{
    assert(i128::MIN <= a * b <= i128::MAX) by (nonlinear_arith);
    (a as i128) * (b as i128)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (a as u128) * (b as u128) alone fails with "possible arithmetic underflow/overflow": the
    solver does not multiply bounds by itself (R1).
H2. Bound the product first with by (nonlinear_arith) (R2). That prover sees only its own
    `requires` and the types of the variables it mentions, so a bound stated on the u64 values
    a, b works, while one stated on u128 copies needs `requires x <= u64::MAX, y <= u64::MAX`.
    For i128 bound both ends.
H3. assert(a * b <= u128::MAX) by (nonlinear_arith); then (a as u128) * (b as u128). The signed
    one: assert(i128::MIN <= a * b <= i128::MAX) by (nonlinear_arith); then the i128 product.
*/
