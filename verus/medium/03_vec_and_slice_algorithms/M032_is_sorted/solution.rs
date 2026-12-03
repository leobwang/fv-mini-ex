// M032 | Is sorted | 5-10 min | <==>, pairwise invariant from adjacent checks [R08]
// GOAL
//   Return true exactly when v is sorted (every earlier element <= every later one).
//   Checking adjacent pairs is enough in the code; the proof must bridge to all pairs.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · is_sorted
  1. The empty Vec is sorted: return true before the loop, so the loop can start at 1.         R2
  2. One loop over the adjacent pairs: for i in 1..v.len(), comparing v[i - 1] with v[i].
  3. The invariant is the point of the exercise (exact formula in H3):
       the prefix v[0..i) is sorted, in the PAIRWISE form of the postcondition               R3
       (every earlier element <= every later one), with the bound v.len() replaced by i.
     The body checks only the pair (v[i - 1], v[i]); the verifier extends the invariant to
     v[i] by itself, through v[i - 1] and transitivity.
  4. In the body: on a descent v[i - 1] > v[i], return false. The `if` condition mentions
     v[i - 1] and v[i]: they are the counterexample that refutes the `forall` (R4), so this
     return proves its direction of the <==> (R1) with nothing more.
  5. After the loop: return true. The invariant at i = v.len() is the postcondition's forall.  R1
  Checkpoints. Without step 1: "invariant not satisfied before loop" on the invariant (with
  v.len() possibly 0, nothing is known about i at loop entry). Without the invariant:
  "postcondition not satisfied" at the final `true`, and the tree marks
  `b ==> forall …` ✘ and `forall … ==> b` ✔. An adjacent invariant
  `forall|k: int| 1 <= k < i ==> v[k - 1] <= v[k]` is rejected before verification: "Could not
  automatically infer triggers for this quantifier".
*/
// BEGIN SPEC
fn is_sorted(v: &Vec<i64>) -> (b: bool)
    ensures b <==> forall|i: int, j: int| 0 <= i < j < v.len() ==> v[i] <= v[j],
// END SPEC
{
    if v.len() == 0 {
        return true;
    }
    for i in 1..v.len()
        invariant
            forall|j: int, k: int| 0 <= j < k < i ==> v[j] <= v[k],
    {
        if v[i - 1] > v[i] {
            return false;
        }
    }
    true
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Return true for the empty Vec first (R2), then compare v[i - 1] with v[i] for each i >= 1 and
    return false on a descent: its `if` condition already holds the counterexample terms (R4).
H2. Invariant: the prefix v[0..i) is pairwise sorted, the postcondition with v.len() replaced by i
    (R3: like the records there, the new element is compared only with the one before it, and
    transitivity does the rest). At i = v.len() it is the `forall` that `return true` needs (R1).
    An adjacent invariant (v[k - 1] <= v[k]) is too weak at the end, and has no automatic trigger.
H3. invariant forall|j: int, k: int| 0 <= j < k < i ==> v[j] <= v[k],
*/
