// M019 | Integer square root | 10-15 min | nonlinear_arith, widening to u64, overflow [R12]
// GOAL
//   Return floor(sqrt(n)): the r with r*r <= n < (r+1)*(r+1). The spec is over unbounded
//   int; the code must not overflow (a u32 squared can need 64 bits). In the comments below
//   x^k is x to the power k (in Rust code `^` would be XOR).
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · isqrt
  1. A counter r: u32 starting at 0, and one while loop that counts r up while the next square
     still fits: (r + 1)^2 <= n, computed in u64, since the square of a u32 can need 64 bits.  R1
  2. Invariants (with the loop test, they are all the body may use):
       r * r <= n                          the first postcondition, kept all along
       (r + 1) * (r + 1) <= a literal      a bound on the test's own product, so the u64       R1
                                           test cannot overflow (the solver cannot get it
                                           from a bound on r)
       r < a literal K                     a bound that keeps the measure K - r >= 0           R2
     and the termination measure: decreases K - r.                                             R2
  3. In the body, before r = r + 1, two nonlinear facts about r + 1:
       a contradiction-style bound: (r + 1)^2 <= n < 2^32 leaves no room for a big r + 1      R3
       a forward bound: from that bound on r + 1, the next test's product (r + 2)^2 fits      R4
     A name bound by `let` inside `proof { }` (say r1 = r + 1) is a ghost int with no type
     bound, so its sign (r1 > 0) must go in the `requires` of each nonlinear assert too.
  4. After the loop the negated test is exactly n < (r + 1) * (r + 1): nothing more to add.
  Checkpoints. Without the bound on (r + 1) * (r + 1): "possible arithmetic underflow/overflow"
  on the loop test (the same if the test squares in u32). Without the R3 step: "invariant not
  satisfied at end of loop body" on the bound on r, and the R4 step's `requires` is "not
  satisfied". Without the R4 step: "invariant not satisfied at end of loop body" on the product
  bound. Without `decreases`: "loop must have a decreases clause". Without r * r <= n:
  "postcondition not satisfied" on it. Without r1 > 0 in the R4 step's `requires`: "assertion
  failed" on it. Without the bound on r the solution still verifies: the R3 step proves
  r + 1 < K inside the body, which is what `decreases` needs.
*/
// BEGIN SPEC
fn isqrt(n: u32) -> (r: u32)
    ensures
        r * r <= n,
        n < (r + 1) * (r + 1),
// END SPEC
{
    let mut r: u32 = 0;
    while (r as u64 + 1) * (r as u64 + 1) <= n as u64
        invariant
            r * r <= n,
            r < 0x1_0000,
            (r + 1) * (r + 1) <= 0x1_0000_0000,  // WHY: the loop test itself must not overflow
        decreases 0x1_0000 - r,
    {
        proof {
            let r1 = r + 1;
            assert(r1 < 0x1_0000) by (nonlinear_arith)
                requires r1 * r1 <= n, n < 0x1_0000_0000, r1 > 0;
            assert((r1 + 1) * (r1 + 1) <= 0x1_0000_0000) by (nonlinear_arith)
                requires r1 < 0x1_0000, r1 > 0;
        }
        r = r + 1;
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Count r up from 0 while (r+1)^2 <= n, squaring in u64 (R1). After the loop the negated test
    is exactly the second postcondition; W1 in the guide is the same pattern for a quotient.
H2. Invariant: r*r <= n; a literal bound on (r+1)*(r+1) so the loop TEST cannot overflow (R1);
    r < 2^16, which keeps the measure 2^16 - r non-negative (R2). In the body, with r1 = r + 1:
    first the contradiction-style bound r1 < 2^16 from r1*r1 <= n < 2^32 (R3), then the forward
    bound (r1 + 1)*(r1 + 1) <= 2^32 from r1 < 2^16 (R4).
H3. invariant r * r <= n, r < 0x1_0000, (r + 1) * (r + 1) <= 0x1_0000_0000,
    decreases 0x1_0000 - r. In the body, with r1 = r + 1:
      assert(r1 < 0x1_0000) by (nonlinear_arith) requires r1 * r1 <= n, n < 0x1_0000_0000, r1 > 0;
      assert((r1 + 1) * (r1 + 1) <= 0x1_0000_0000) by (nonlinear_arith) requires r1 < 0x1_0000, r1 > 0;
*/
