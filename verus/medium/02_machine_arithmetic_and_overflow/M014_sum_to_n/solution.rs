// M014 | Sum 0..n by a loop | 5-10 min | while, invariant, nonlinear_arith, overflow [R03]
// GOAL
//   Compute 0 + 1 + ... + n with a loop (no closed formula in the code) and prove the
//   result equals n(n+1)/2. The precondition bounds n so every partial sum fits in u64.
//   The check does not see the loop, only the result: the closed formula passes too, but it skips
//   the invariant, which is what this exercise teaches.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · sum_to_n
  1. A counter i and an accumulator s, both u64 starting at 0, and one loop: while i < n, with
     decreases n - i. In the body add 1 to i, then add the new i to s.                        R1
  2. Invariants. Inside the loop the `requires` are not known, so restate what you need (R2):
       i <= n                              with NOT i < n, gives i == n after the loop       R1
       n <= 1_000_000                      restated from `requires`                          R2
       s is the sum 0 + 1 + ... + i        stated without division: 2 * s == …
       s <= i * K                          a linear bound, so `s + i` cannot overflow         R3
         (K: the most one pass can add; the exact invariant above is a product of variables,
          so the solver gets no bound on s from it)
  3. In the body, before the updates: the exact invariant at i + 1 needs a product identity
     (multiply out the new right-hand side); state it with `by (nonlinear_arith)`.            R4
  4. After the loop: i == n, and the postcondition follows from the exact invariant at i = n
     (dividing by the literal 2 is linear): nothing more to add.
  Checkpoints. Without the R4 step: "invariant not satisfied at end of loop body" on the exact
  invariant. Without the bound on s: "possible arithmetic underflow/overflow" on `s + i`. Without
  the restated `requires`: the same overflow, and "invariant not satisfied at end of loop body"
  on the bound on s. Without the exact invariant: "postcondition not satisfied". Without
  `decreases`: "loop must have a decreases clause".
*/
// BEGIN SPEC
fn sum_to_n(n: u64) -> (r: u64)
    requires n <= 1_000_000,
    ensures r == n * (n + 1) / 2,
// END SPEC
{
    let mut s: u64 = 0;
    let mut i: u64 = 0;
    while i < n
        invariant
            i <= n <= 1_000_000,
            2 * s == i * (i + 1),
            s <= i * 1_000_000,  // WHY: lets Verus prove `s + i` cannot overflow
        decreases n - i,
    {
        assert((i + 1) * (i + 2) == i * (i + 1) + 2 * (i + 1)) by (nonlinear_arith);
        i = i + 1;
        s = s + i;
    }
    s
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep a counter i and an accumulator s in a while loop (R1); the invariant links s to i, not to
    n. The loop forgets the `requires`, so restate the bound on n (R2).
H2. Invariant: i <= n and the restated bound on n (R1, R2), the running sum without division as
    `2 * s == i * (i + 1)`, and a linear bound `s <= i * K` so `s + i` cannot overflow (R3). The
    step from i to i + 1 is a product identity: state it with `by (nonlinear_arith)` (R4).
H3. invariant i <= n <= 1_000_000, 2 * s == i * (i + 1), s <= i * 1_000_000,
    and in the body, before updating:
    assert((i + 1) * (i + 2) == i * (i + 1) + 2 * (i + 1)) by (nonlinear_arith);
*/
