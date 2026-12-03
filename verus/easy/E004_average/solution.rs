// E004 | Average without overflow | 2-3 min | int, as int, overflow
// GOAL
//   Return the floor of the average of a and b, for every pair of u64 values.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · average
  1. The spec's a as int + b as int is an int: spec arithmetic never overflows. The same sum
     in exec code is a u64 with an overflow goal, and nothing bounds a, b: never form a + b.   R1
  2. Halve each argument with / 2 and keep what is left over with % 2. Division and remainder
     by a literal never overflow, and the two halves add up to at most u64::MAX - 1.          R2
  3. Add the carry: the floor of the average is one more than the sum of the halves exactly
     when both remainders are 1. Write it with / and % by 2 too; every divisor is a literal, so
     the verifier proves the whole equation by itself.
                                      R2 (its probes; its step is for variable divisors only)
  Checkpoints. The direct (a + b) / 2: "possible arithmetic underflow/overflow" on a + b, with
  ✘ a + b < 18446744073709551616. Without the carry (a / 2 + b / 2 alone): "postcondition not
  satisfied" on the ensures.
*/
// BEGIN SPEC
fn average(a: u64, b: u64) -> (r: u64)
    ensures r == (a as int + b as int) / 2,
// END SPEC
{
    // WHY: halve first, then add back the carry of the two low bits.
    a / 2 + b / 2 + (a % 2 + b % 2) / 2
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Avoid ever forming a + b in u64: its overflow goal fails for large a, b (R1).
H2. Halve each argument separately with / 2 and keep the remainders with % 2 (R2), then correct
    for the case where both are odd. All divisors are literals, so R2's probes apply and its
    nonlinear_arith step (for variable divisors only) is not needed.
H3. a / 2 + b / 2 + (a % 2 + b % 2) / 2   (or: if a <= b { a + (b - a) / 2 } else { ... })
*/
