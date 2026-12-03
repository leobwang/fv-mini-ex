// E017 | Triangular closed form | 2-3 min | proof block in exec code
// GOAL
//   Compute tri(n) = 0 + 1 + ... + n in O(1) with n * (n + 1) / 2.
//   lemma_tri is provided; call it from exec code.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · tri_fast
  1. Widen n to u64 first, let m = n as u64: on u32, n + 1 and n * (n + 1) can overflow.       R2
  2. Call lemma_tri at n inside a proof block (exec code cannot call a proof fn directly).
     Its ensures, 2 * tri(n) == n * (n + 1), is then known for the rest of the function.       R1
  3. Before the multiplication, one assert(...) by (nonlinear_arith) that m * (m + 1) is at
     most u64::MAX, with the u32 bound on m restated in its `requires`.                         R2
  4. Return m * (m + 1) / 2: with step 2 known, the verifier sees that this is tri(n).
  Checkpoints. Without step 2: "postcondition not satisfied" on the ensures. Without step 3:
  "possible arithmetic underflow/overflow" on m * (m + 1). With step 3 but no `requires`:
  "assertion failed" on that assert. Without step 1 (computing on u32, then casting): the
  overflow error on n + 1 and on n * (n + 1).
*/
// BEGIN SPEC
spec fn tri(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { n + tri((n - 1) as nat) }
}

proof fn lemma_tri(n: nat)
    ensures 2 * tri(n) == n * (n + 1),
    decreases n,
{
    // Provided.
    if n > 0 {
        lemma_tri((n - 1) as nat);
        assert(2 * tri(n) == n * (n + 1)) by (nonlinear_arith)
            requires
                n > 0,
                tri(n) == n + tri((n - 1) as nat),
                2 * tri((n - 1) as nat) == (n - 1) * n;
    }
}

fn tri_fast(n: u32) -> (r: u64)
    ensures r == tri(n as nat),
// END SPEC
{
    let m = n as u64;
    proof {
        lemma_tri(n as nat);
    }
    assert(m * (m + 1) <= u64::MAX) by (nonlinear_arith)
        requires m <= u32::MAX;
    m * (m + 1) / 2
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two things to justify: the formula, which lemma_tri gives once it is called (R1), and that
    m * (m + 1) fits in u64 (R2).
H2. Widen n to u64 first. Call lemma_tri in a proof block (R1). Bound the product with
    by (nonlinear_arith), restating m <= u32::MAX in its `requires` (R2):
    (2^32 - 1) * 2^32 < 2^64.
H3. proof { lemma_tri(n as nat); }  assert(m * (m + 1) <= u64::MAX) by (nonlinear_arith) requires m <= u32::MAX;
*/
