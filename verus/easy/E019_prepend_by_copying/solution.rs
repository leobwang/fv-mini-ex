// E019 | Prepend by copying | 2-3 min | Seq, seq![], +, subrange
// GOAL
//   Return a new Vec holding x followed by the elements of v.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · prepend
  1. Start the result with x: a new Vec r, then push x (now r@ == seq![x]).                    R1
  2. One loop, for i in 0..v.len(), whose body pushes v[i] onto the end of r.                 R1
  3. Invariant: "r holds x followed by the part of v copied so far". Its shape is a Seq
     literal + a subrange of v@ that ends at i (written i as int), as in W1:                   R1 R2 W1
       r@ == seq![…] + v@.subrange(…, i as int)
     It must hold at i = 0, before anything of v is copied, so x has to appear in it.
  4. After the loop i == v.len(), so the subrange is all of v@ and the invariant is the
     postcondition: nothing more to add (== on Seqs is checked element by element).
  Checkpoints. Without the push of x in step 1: "invariant not satisfied before loop". Without
  the invariant: "postcondition not satisfied". Without the push in the body: "invariant not
  satisfied at end of loop body". An invariant without x in front,
  r@ == v@.subrange(0, i as int): "invariant not satisfied before loop" and "postcondition not
  satisfied".
*/
// BEGIN SPEC
fn prepend(v: &Vec<u64>, x: u64) -> (r: Vec<u64>)
    ensures r@ == seq![x] + v@,
// END SPEC
{
    let mut r: Vec<u64> = Vec::new();
    r.push(x);
    for i in 0..v.len()
        invariant r@ == seq![x] + v@.subrange(0, i as int),
    {
        r.push(v[i]);
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Push x first, then copy v element by element with push (R1), in a for loop over 0..v.len().
H2. The invariant says r holds x followed by the part of v copied so far: a seq![…] literal (R1)
    + v@.subrange(0, i as int) (R2), like w1_framed_tail (W1) with x as the header and 0 as the
    start. At the end i == v.len(), so the subrange is all of v@.
H3. invariant r@ == seq![x] + v@.subrange(0, i as int),
*/
