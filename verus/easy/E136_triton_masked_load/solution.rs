// E136 | Masked load with a fill value | 1-2 min | Triton masked load, Vec index precondition, branch condition as a bounds proof, if-expression in ensures
// GOAL
//   Model: one lane of the Triton load tl.load(x_ptr + offs, mask=offs < n, other=other), with
//   int values (i32). x is the buffer the pointer points into, n the number of valid elements
//   (n <= x.len(): the buffer may be longer, with padding after the n valid elements), offs this
//   lane's offset, and other the fill value. A lane whose mask offs < n holds reads x[offs]; any
//   other lane reads nothing and gets other. offs may be any usize, also past x.len().
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · masked_load
  1. Test the mask in an if: the then branch knows it, the else branch knows its negation.     R2
  2. Then branch: read the element. The read needs offs < x.len(), and the mask together with
     the requires n <= x.len() gives it: the mask is the bounds proof.                         R1
  3. Else branch: the fill value.
  4. Each branch returns the value its arm of the ensures names, so the test must be exactly
     the ensures' condition, offs < n.                                                         R3
  Checkpoints. Reading the element without the if: "precondition not satisfied" on the read
  (and "postcondition not satisfied"). Testing offs < x.len() instead of offs < n:
  "postcondition not satisfied" on the ensures. Try each on a copy: tools/check-file <copy>.
*/
// BEGIN SPEC
// MODELS: Triton tutorial 01-vector-add: x = tl.load(x_ptr + offsets, mask=mask),
//   with mask = offsets < n_elements, plus tl.load's fill value other= for masked-off lanes
fn masked_load(x: &Vec<i32>, offs: usize, n: usize, other: i32) -> (r: i32)
    requires
        n <= x.len(),
    ensures
        r == if offs < n { x[offs as int] } else { other },
// END SPEC
{
    if offs < n { x[offs] } else { other }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The ensures already has the shape of the answer: an if on the mask (R3).
H2. Write an exec if on the same condition as the ensures (R2). In the then branch the test plus
    the requires prove the read in bounds (R1); the else branch returns the fill value.
H3. if offs < n { x[offs] } else { other }
*/
