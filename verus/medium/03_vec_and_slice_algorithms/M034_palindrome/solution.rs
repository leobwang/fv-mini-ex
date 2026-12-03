// M034 | Palindrome check | 10-15 min | two indices, <==>, assert forall [R17]
// GOAL
//   Return true exactly when v reads the same forwards and backwards.
//   With n = v.len(), the loop invariant compares v[k] with its mirror v[n - 1 - k]; Verus
//   picks no trigger for such a forall, so mark v[k] with #[trigger] yourself.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · is_palindrome
  1. Cache the length, let n = v.len(); a counter i: usize from 0; one loop: while i < n / 2,
     with decreases n / 2 - i (it counts up).                                                R1
  2. Invariants. Inside the loop facts from before it are forgotten, so restate what you need:
       n == v.len()                 the cached length                                        R3
       i <= n / 2                   the counter's range (harmless; the proof does not need it)
       the outer pairs checked so far match:
         forall|k: int| 0 <= k < i ==> … v[k] … v[n - 1 - k] …                               R4
         (#[trigger] on v[k]: Verus picks no trigger for a forall over v[k] and v[n - 1 - k])
  3. In the body: compare v[i] with its mirror v[n - 1 - i] (safe: i < n / 2 <= n) and
     return false at the first mismatch; otherwise i += 1.                                   R2 R6
  4. After the loop, return true. The right half of the postcondition (k >= n / 2) is the pairs
     invariant at the mirror index n - 1 - k; the middle of an odd-length v is its own mirror.
     The postcondition itself mentions v[v.len() - 1 - k], so Verus finds this alone (R5). If
     it does not, prove the forall with assert forall … by { … } naming the mirror term (W2).  R5
  Checkpoints. Without `n == v.len()`: "precondition not satisfied" on v[i] and on
  v[n - 1 - i], and "postcondition not satisfied" at `return false`. Without the pairs
  invariant: "assertion failed" on the solution's assert forall and on its mirror assert
  (without that block: "postcondition not satisfied" at the end). Without #[trigger] on v[k]: "Could not
  automatically infer triggers for this quantifier". Without the decreases: "loop must have a
  decreases clause". Without `return false`: "invariant not satisfied at end of loop body" on
  the pairs invariant. Deleting `i <= n / 2`, or the solution's whole assert forall block:
  still verifies.
*/
// BEGIN SPEC
fn is_palindrome(v: &Vec<u8>) -> (b: bool)
    ensures b <==> forall|i: int| 0 <= i < v.len() ==> #[trigger] v[i] == v[v.len() - 1 - i],
// END SPEC
{
    let n = v.len();
    let mut i: usize = 0;
    while i < n / 2
        invariant
            n == v.len(),
            i <= n / 2,
            forall|k: int| 0 <= k < i ==> #[trigger] v[k] == v[n - 1 - k],
        decreases n / 2 - i,
    {
        if v[i] != v[n - 1 - i] {
            return false;
        }
        i += 1;
    }
    assert forall|k: int| 0 <= k < n implies #[trigger] v[k] == v[n - 1 - k] by {
        if k >= n / 2 && k < n - n / 2 {
            assert(k == n - 1 - k);
        } else if k >= n / 2 {
            assert(v[n - 1 - k] == v[n - 1 - (n - 1 - k)]);
        }
    }
    true
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compare v[i] with its mirror v[n - 1 - i] for i < n / 2 (R2); return false at the first
    mismatch (R6).
H2. A while loop counting up, decreases n / 2 - i (R1). Invariant: the cached length n == v.len()
    (R3) and "the first i outer pairs match", triggered on v[k] (R4). After the loop the right half
    of the postcondition is the left half seen from the mirror index (R5); the middle index of an
    odd-length Vec is its own mirror. If Verus does not see it, use assert forall (W2).
H3. invariant n == v.len(), i <= n / 2, forall|k: int| 0 <= k < i ==> #[trigger] v[k] == v[n - 1 - k],
    decreases n / 2 - i
*/
