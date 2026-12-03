// M040 | All distinct | 10-15 min | nested loops, two-index invariant, early return
// GOAL
//   Return true iff no two positions of v hold the same value. Quadratic nested loops are fine.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · all_distinct
  1. let n = v.len(); an outer loop for i in 0..n over the smaller index of a pair.
  2. Outer invariants (inside the loop only these are known):
       n == v.len()                     so the inner loop's restated copy holds on entry
       rows below i are done: every pair (p, q) with p < i and p < q < n is distinct      R3
         (a two-index forall; at i = n it is the postcondition)
  3. An inner loop for j in (i + 1)..n over the larger index, so only pairs p < q.          R1
     Inner invariants:
       n == v.len()                     restated: the inner loop does not see the outer one  R1
       row i so far: v[i] differs from every v[q] with i < q < j                            R2
     Not needed: i < n (the range already gives i + 1 <= j < n) or a copy of the rows-done
     fact (the inner loop modifies none of v, i, n, so that fact is still known after it).
  4. In the body: if v[i] == v[j], return false at once; that pair is the counterexample.  R4
  5. After the outer loop: return true. Nothing more to add.
  Checkpoints. Without the inner n == v.len(): "precondition not satisfied" on v[i] and on
  v[j]. Without the row invariant: "invariant not satisfied at end of loop body" on the outer
  rows-done invariant. Without the outer rows-done invariant: "postcondition not satisfied"
  (the ensures clause, for the final `true`). Without the outer n == v.len(): the inner one is
  "invariant not satisfied before loop".
*/
// BEGIN SPEC
fn all_distinct(v: &Vec<u64>) -> (b: bool)
    ensures b <==> (forall|i: int, j: int| 0 <= i < j < v.len() ==> v[i] != v[j]),
// END SPEC
{
    let n = v.len();
    for i in 0..n
        invariant
            n == v.len(),
            forall|p: int, q: int| 0 <= p < i && p < q < n ==> v[p] != v[q],
    {
        for j in (i + 1)..n
            invariant
                n == v.len(),
                forall|q: int| i < q < j ==> v[i as int] != v[q],
        {
            if v[i] == v[j] {
                return false;
            }
        }
    }
    true
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Check each pair once: the smaller index i in the outer loop, the larger index j in an inner
    loop that starts at i + 1 (R1). A pair with v[i] == v[j] is the counterexample: return false
    right there (R4).
H2. Outer invariant: every pair whose smaller index is below i is distinct (R3). Inner invariant:
    v[i] differs from the part of row i scanned so far, i < q < j (R2), with n == v.len()
    restated (R1). After the inner loop (j == n) the two together are the outer invariant for
    i + 1.
H3. outer: n == v.len(),  forall|p: int, q: int| 0 <= p < i && p < q < n ==> v[p] != v[q]
    inner: n == v.len(),  forall|q: int| i < q < j ==> v[i as int] != v[q]
*/
