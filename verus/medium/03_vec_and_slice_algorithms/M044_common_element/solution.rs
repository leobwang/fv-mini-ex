// M044 | Common element of sorted Vecs | 10-15 min | two pointers, pair-exclusion invariant
// GOAL
//   Decide whether two sorted Vecs share a value, in one linear pass with two indices.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · has_common
  1. Two indices i, j: usize, both starting at 0, and one loop that stops when either runs out:
       while i < a.len() && j < b.len()    decreases a.len() - i + b.len() - j               R1
     (each pass moves one index, so only the sum of the two distances shrinks every time)
  2. Invariants. Inside the loop the `requires` are not known, so restate what you need (R2):
       i <= a.len(), j <= b.len()          bounds (optional here: the guard covers each pass)  R1
       sorted(a@), sorted(b@)              restated from `requires`                            R2
       the pairs already ruled out:  forall|p: int, q: int| … (p < i || q < j) ==> a[p] != b[q]  R3
         (an L-shaped region of the a.len() × b.len() grid: every pair whose a-index is below i
          or whose b-index is below j is a mismatch)
  3. In the body compare a[i] and b[j]:
       equal:        return true; the test mentioned a[i] and b[j], the exists' witnesses     R4
       a[i] < b[j]:  i += 1. Row i is ruled out: a[i] < b[j] <= b[q] for every q >= j        R2 R3
       a[i] > b[j]:  j += 1, the mirror image (column j is ruled out, by sorted(a@)).
  4. After the loop i == a.len() or j == b.len(), so the region is every pair: return false.  R3
  Checkpoints. Without `decreases`: "loop must have a decreases clause", reported before any
  verification. Without sorted(a@) or without sorted(b@) in the invariant: "invariant not
  satisfied at end of loop body" on the region invariant. Without the region invariant:
  "postcondition not satisfied" at the final `false`.
*/
// BEGIN SPEC
spec fn sorted(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j]
}

fn has_common(a: &Vec<u64>, b: &Vec<u64>) -> (r: bool)
    requires sorted(a@), sorted(b@),
    ensures r <==> exists|i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() && a[i] == b[j],
// END SPEC
{
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < a.len() && j < b.len()
        invariant
            i <= a.len(), j <= b.len(),
            sorted(a@), sorted(b@),
            forall|p: int, q: int| 0 <= p < a.len() && 0 <= q < b.len() && (p < i || q < j)
                ==> a[p] != b[q],
        decreases a.len() - i + b.len() - j,
    {
        if a[i] == b[j] {
            return true;
        } else if a[i] < b[j] {
            i += 1;
        } else {
            j += 1;
        }
    }
    false
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compare a[i] and b[j]: equal means done (R4); otherwise advance the side with the smaller
    value, in R1's two-index loop.
H2. The invariant is R3's region of ruled-out pairs: every pair with p < i or q < j is a mismatch.
    Advancing i past a[i] < b[j] is safe: a[i] < b[j] <= b[q] for every q >= j, which needs
    sorted(b@) restated in the invariant (R2). W1 rules out a whole row the same way.
H3. invariant i <= a.len(), j <= b.len(), sorted(a@), sorted(b@),
      forall|p: int, q: int| 0 <= p < a.len() && 0 <= q < b.len() && (p < i || q < j) ==> a[p] != b[q],
    decreases a.len() - i + b.len() - j
*/
