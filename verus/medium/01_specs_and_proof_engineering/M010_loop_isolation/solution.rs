// M010 | Loop isolation | 5-10 min | #[verifier::loop_isolation(false)], nonlinear bound
// GOAL
//   Compute r[i] = a * x[i] + y[i]. The loop body needs every precondition. Instead of copying
//   them all into the invariant, turn off loop isolation so the loop sees the facts that hold
//   before it (facts about variables the loop does not modify stay true).
// BANNED: rlimit
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · axpy
  1. Put #[verifier::loop_isolation(false)] above `fn axpy` (outside the spec region): the loop
     then sees all four `requires`, so nothing has to be copied into the invariant.             R1
  2. A new Vec r and one loop: for i in 0..x.len(), one push per pass.                          R3
  3. Invariants. Thanks to R1 they only talk about r:
       r.len() == i                                where the next push lands                   R3
       every entry pushed so far is right:  forall|k: int| 0 <= k < i ==> r[k] == …            R3
         (the second postcondition, with the bound x.len() replaced by i)
  4. In the body: name the element (let xi = x[i];), bound the product a * xi with one
     nonlinear step from a <= 1000 and xi <= 1000 (R2), then push a * xi + y[i]. The `+ y[i]`
     needs no extra step: a * xi <= 1_000_000 and y[i] <= 1_000_000 are linear facts.
  5. After the loop the invariants at i = x.len() are the postconditions: nothing more to add.
  Checkpoints. Without the R1 attribute: "requires not satisfied" on both `requires` of the
  nonlinear step (a <= 1000 and xi <= 1000 are not known inside an isolated loop). Without the
  R2 step: "possible arithmetic underflow/overflow" twice, on `a * xi` and on the sum
  `a * xi + y[i]`. Without r.len() == i: "invariant not satisfied at end of loop body" on the
  entries invariant, and "postcondition not satisfied" on r.len() == x.len(). Without the
  entries invariant: "postcondition not satisfied" on the second `ensures`.
*/
#[verifier::loop_isolation(false)]
// BEGIN SPEC
fn axpy(a: u64, x: &Vec<u64>, y: &Vec<u64>) -> (r: Vec<u64>)
    requires
        x.len() == y.len(),
        a <= 1000,
        forall|i: int| 0 <= i < x.len() ==> x[i] <= 1000,
        forall|i: int| 0 <= i < y.len() ==> y[i] <= 1_000_000,
    ensures
        r.len() == x.len(),
        forall|i: int| 0 <= i < x.len() ==> r[i] == a * x[i] + y[i],
// END SPEC
{
    let mut r: Vec<u64> = Vec::new();
    for i in 0..x.len()
        invariant
            r.len() == i,
            forall|k: int| 0 <= k < i ==> r[k] == a * x[k] + y[k],
    {
        let xi = x[i];
        assert(a * xi <= 1_000_000) by (nonlinear_arith) requires a <= 1000, xi <= 1000;
        r.push(a * xi + y[i]);
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Build r with push in a for loop over 0..x.len() (R3). The loop body needs the bounds from
    `requires`: get them into the loop without copying them (R1).
H2. Put #[verifier::loop_isolation(false)] above `fn axpy` (R1); then the invariant only needs to
    talk about r: its length and the entries pushed so far (R3). The product a * x[i] still needs
    a nonlinear bound to rule out overflow (R2). W1 in the guide combines all three.
H3. invariant r.len() == i, forall|k: int| 0 <= k < i ==> r[k] == a * x[k] + y[k],
    body: let xi = x[i];
          assert(a * xi <= 1_000_000) by (nonlinear_arith) requires a <= 1000, xi <= 1000;
*/
