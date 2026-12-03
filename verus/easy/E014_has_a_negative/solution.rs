// E014 | Has a negative | 1-3 min | exists, witness
// GOAL
//   Return whether v contains a negative element.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · has_neg
  1. One loop: for i in 0..v.len().                                                           R2
  2. One invariant: no negative in the scanned part v[0..i), a forall over the prefix
     (forall|j: int| 0 <= j < i ==> …).                                                       R2
  3. In the body: test v[i] < 0 and return true right there. The test puts the witness v[i]
     in front of the verifier, so the `exists` is proved at that return.                      R1
  4. After the loop: return false. The invariant at i = v.len() covers the whole Vec, so no
     index is a witness.                                                                      R2
  Checkpoints. Without the invariant: "postcondition not satisfied" on the ensures, at the
  final false (both directions of the == get a ✘). Without the test and its return true:
  "invariant not satisfied at end of loop body" on the invariant.
*/
// BEGIN SPEC
fn has_neg(v: &Vec<i64>) -> (r: bool)
    ensures r == (exists|i: int| 0 <= i < v.len() && v[i] < 0),
// END SPEC
{
    for i in 0..v.len()
        invariant forall|j: int| 0 <= j < i ==> v[j] >= 0,
    {
        if v[i] < 0 {
            return true;
        }
    }
    false
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Scan v with a for loop; return true as soon as a test finds a negative element, and false
    after the loop (R2).
H2. Returning true: the test v[i] < 0 just above the return mentions v[i], the witness the
    `exists` needs (R1). Returning false: an invariant "no negative in the scanned part v[0..i)"
    (R2), which at i = v.len() rules out every index.
H3. invariant forall|j: int| 0 <= j < i ==> v[j] >= 0,
*/
