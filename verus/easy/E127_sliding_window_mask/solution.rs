// E127 | Sliding-window causal mask | 1-2 min | usize subtraction underflow, && short-circuit guard, attends spec
// GOAL
//   Positions are token indices 0, 1, 2, … in one sequence. Under causal attention with a sliding
//   window of w positions (Mistral), the query at position q may attend the key at position k when
//   k is not in the future (k <= q) and is fewer than w positions back (q - k < w): attends(q, k, w).
//   For every q, k, w: usize (no requires), return r == attends(q, k, w) without a panic.
//
// GUIDE
//   Entries R1–R2 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · may_attend
  1. One boolean expression: two tests joined by &&, the causal test k <= q on the left.      R2
  2. The window test q - k < w on the right. && runs it only when k <= q, so the exec
     subtraction cannot go below 0 (R1). Keep the subtraction: q < k + w swaps the underflow
     for an overflow near usize::MAX (W1).
  3. Return it. The spec's arithmetic is on int, so nothing more is needed.
  Checkpoints. Without the step-1 test, or with the two tests in the other order: "possible
  arithmetic underflow/overflow" on q - k. With q < k + w as the window test: the same error
  on k + w.
*/
// BEGIN SPEC
spec fn attends(q: int, k: int, w: int) -> bool {
    k <= q && q - k < w
}

fn may_attend(q: usize, k: usize, w: usize) -> (r: bool)
    ensures
        r == attends(q as int, k as int, w as int),
// END SPEC
{
    k <= q && q - k < w
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. In exec code, q - k on usize must stay >= 0, and nothing says k <= q (R1). What is known at
    the point where the subtraction runs?
H2. && evaluates its right side only when its left side is true, and the verifier checks the right
    side knowing that (R2). Put the test that makes the subtraction safe on the left.
H3. k <= q && q - k < w
*/
