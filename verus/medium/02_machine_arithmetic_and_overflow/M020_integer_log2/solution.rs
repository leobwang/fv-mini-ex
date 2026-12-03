// M020 | Integer log2 | 10-15 min | halving loop, nonlinear invariant, by (nonlinear_arith)
// GOAL
//   floor(log2 n): halve m = n until it reaches 1, counting the steps r. Prove
//   pow2(r) <= n < pow2(r + 1).
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · ilog2
  1. Start: m = n (the part still to halve) and r = 0 (halvings so far). Before the loop, state
     pow2(0) == 1: the invariants hold pow2(r) inside products, where it is not worked out.   R1
  2. One loop: while m > 1, with decreases m. Each pass halves m and adds 1 to r.
  3. Invariants:
       m >= 1                     survives the loop: with !(m > 1) it gives m == 1           R2
       r + m <= n                 a bound, so `r + 1` cannot overflow (m drops by >= 1)      R3
       n is sandwiched between pow2(r) * m and pow2(r) * (m + 1)
                                  two clauses, `pow2(r as nat) * m <= n` and `n < …`; at
                                  m == 1 they are the postcondition (exact clauses: H3)
  4. In the body, before the update: name p = pow2(r) with `let ghost`, then one nonlinear
     step per sandwich clause: halving m while p doubles does not raise the lower product
     and does not lower the upper one. Then m = m / 2 and r = r + 1.                         R4
  5. After the loop m == 1: turn p * (m + 1) into 2 * p with one nonlinear step. That
     pow2(r + 1) == 2 * pow2(r) is one unfolding, which the verifier finds by itself.         R5
  Checkpoints. Without the R1 step: "invariant not satisfied before loop" on both sandwich
  clauses. Without an R4 step: "invariant not satisfied at end of loop body" on the clause it
  serves. Without r + m <= n: "possible arithmetic underflow/overflow" on r = r + 1. Without
  m >= 1: "requires not satisfied" at the R5 step (m == 1 is no longer known) and "postcondition
  not satisfied". Without the R5 step: "postcondition not satisfied".
*/
// BEGIN SPEC
spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

fn ilog2(n: u64) -> (r: u64)
    requires n >= 1,
    ensures pow2(r as nat) <= n < pow2(r as nat + 1),
// END SPEC
{
    let mut m: u64 = n;
    let mut r: u64 = 0;
    assert(pow2(0) == 1);
    while m > 1
        invariant
            m >= 1,
            r + m <= n,       // WHY: bounds r, so r + 1 cannot overflow
            pow2(r as nat) * m <= n,
            n < pow2(r as nat) * (m + 1),
        decreases m,
    {
        let ghost p = pow2(r as nat);
        assert(2 * p * (m / 2) <= p * m) by (nonlinear_arith);
        assert(p * (m + 1) <= 2 * p * (m / 2 + 1)) by (nonlinear_arith);
        m = m / 2;
        r = r + 1;
    }
    let ghost p = pow2(r as nat);
    assert(p * (m + 1) == 2 * p) by (nonlinear_arith) requires m == 1;
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. n is sandwiched between two multiples of pow2(r): pow2(r) * m <= n < pow2(r) * (m + 1). At
    m == 1 that is the goal. (W1 keeps an equation of the same kind, pow3(k) * m == n.)
H2. Start with pow2(0) == 1 (R1). Invariants: m >= 1 (R2), r + m <= n for the `r + 1` (R3), and
    the two sandwich clauses. When m becomes m / 2 and pow2(r) doubles, each clause needs one
    `by (nonlinear_arith)` step (R4), with p = pow2(r) named by `let ghost`:
    2p(m/2) <= pm and p(m+1) <= 2p(m/2 + 1). After the loop m == 1: turn p * (m + 1) into 2 * p
    the same way (R5).
H3. invariant m >= 1, r + m <= n, pow2(r as nat) * m <= n, n < pow2(r as nat) * (m + 1)
    in the body, with  let ghost p = pow2(r as nat);
      assert(2 * p * (m / 2) <= p * m) by (nonlinear_arith);
      assert(p * (m + 1) <= 2 * p * (m / 2 + 1)) by (nonlinear_arith);
*/
