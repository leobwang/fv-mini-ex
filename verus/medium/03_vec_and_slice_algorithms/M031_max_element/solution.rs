// M031 | Max element | 5-10 min | for, forall, exists, ghost witness [R05]
// GOAL
//   Return the maximum of a non-empty Vec: it is >= every element and equals some element.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · max_element
  1. Before the loop: the candidate m = v[0] and a ghost index w = 0 that says where m sits     R2
     (let ghost mut w: int = 0;). Element 0 is then handled, so the loop is for i in 1..v.len(). R1
  2. Invariants. Each must already hold at i = 1, from the two lines before the loop (R1):
       m bounds the part scanned so far:   forall|k: int| 0 <= k < i ==> …                       R4
       w is a valid index:                 0 <= w < v.len()                                      R2
       w is where m sits:                  v[w] == m                                             R2
  3. In the body: when v[i] beats m, take it, and move the ghost index along in a proof block
     (proof { w = …; }), so that v[w] == m stays true.                                           R2
  4. After the loop the bound invariant at i = v.len() is the first postcondition, and v[w] with
     v[w] == m and w in range is the witness term for the `exists` (R3): nothing more to add.
  Checkpoints. Without the proof-block update of w: "invariant not satisfied at end of loop body"
  on v[w] == m. Without the range invariant, or without v[w] == m: "postcondition not satisfied"
  on the `exists` postcondition. Without the bound invariant: "postcondition not satisfied" on the
  `forall` postcondition.
*/
// BEGIN SPEC
fn max_element(v: &Vec<i64>) -> (r: i64)
    requires v.len() > 0,
    ensures
        forall|i: int| 0 <= i < v.len() ==> v[i] <= r,
        exists|i: int| 0 <= i < v.len() && v[i] == r,
// END SPEC
{
    let mut m = v[0];
    let ghost mut w: int = 0;
    for i in 1..v.len()
        invariant
            0 <= w < v.len(),
            v[w] == m,
            forall|k: int| 0 <= k < i ==> v[k] <= m,
    {
        if v[i] > m {
            m = v[i];
            proof { w = i as int; }
        }
    }
    m
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start from m = v[0] and scan the rest with for i in 1..v.len() (R1). The `exists` needs a
    witness, so remember WHERE m came from in a ghost variable (R2).
H2. Three invariants: m bounds the prefix seen so far (R4, as R4's running total bounds the
    elements it has added); the ghost index w is in range and v[w] == m (R2). After the loop v[w]
    is the term that proves the `exists` (R3). When v[i] > m, update m and, in a proof block, w.
H3. invariant 0 <= w < v.len(), v[w] == m, forall|k: int| 0 <= k < i ==> v[k] <= m,
*/
