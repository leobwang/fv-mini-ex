// E069 | Termination via a proof | 1-2 min | decreases .. via, #[via_fn], nonlinear_arith
// GOAL
//   num_digits(n, b) is the number of digits of n written in base b (b >= 2; it is 1 when b < 2).
//   Its recursive call is on n / b, and Verus cannot see n / b < n by itself (division by a
//   variable is nonlinear), so the frozen definition proves termination "via" the proof fn
//   num_digits_decreases. Write that proof fn's body so the termination check passes.
//
// GUIDE
//   Entry R1 (the one new construct) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · num_digits_decreases
  1. The body starts knowing nothing about n and b. Restate the condition of the branch that
     makes the recursive call, as an `if` (the negation of the base case's condition).        R1
  2. Inside the `if`, prove that the measure shrinks, n / b < n, in one nonlinear step whose
     `requires` are the two facts the branch gives (ANNOTATION_EFFECTS: nonlinear_arith).     R1
  Checkpoints. With the body empty: "could not prove termination" on the recursive call
  num_digits(n / b, b). With step 2 but without the `if`: "requires not satisfied" on the
  step's requires. With a plain assert (no `by (nonlinear_arith)`): "assertion failed".
*/
// BEGIN SPEC
spec fn num_digits(n: nat, b: nat) -> nat
    decreases n via num_digits_decreases
{
    if b < 2 || n < b { 1 } else { 1 + num_digits(n / b, b) }
}

#[via_fn]
proof fn num_digits_decreases(n: nat, b: nat)
// END SPEC
{
    if !(b < 2 || n < b) {
        assert(n / b < n) by (nonlinear_arith) requires b >= 2, n >= b;
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The termination goal of the recursive call is checked at the end of the via fn, under the
    condition of the branch that makes the call; the via fn's body supplies the facts (R1).
H2. In the via fn, restate that branch with an `if`, and inside it prove n / b < n. Division by a
    variable needs `by (nonlinear_arith)`, given b >= 2 and n >= b as its `requires` (R1).
H3. if !(b < 2 || n < b) { assert(n / b < n) by (nonlinear_arith) requires b >= 2, n >= b; }
*/
