// M015 | Is sorted | 5-10 min | pair quantifier, adjacent check [R08]
// GOAL
//   Decide sortedness with ONE pass over adjacent pairs, against an all-pairs spec.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · IsSorted
  1. An empty array is sorted: return true at once. Afterwards a has an element.               R4
  2. A counter i (start 0) and one loop over adjacent pairs: while i + 1 < a.Length.           R4
  3. Two invariants:
       i stays an index of a:                   0 <= i < a.Length                              R4
       the scanned part a[0], ..., a[i] (i included) is sorted in the ALL-PAIRS form
       (the spec's quantifier with the bound a.Length moved to i):
                                                forall p, q :: … ==> a[p] <= a[q]               R1
  4. In the body: if the pair (i, i + 1) is out of order, return false: that pair refutes the
     spec's quantifier. Otherwise a[i] <= a[i + 1] is known, and i := i + 1 keeps the
     all-pairs invariant without help.                                                         R3, R2
  5. After the loop i == a.Length - 1, so the scanned part is the whole array: return true.    R4
  Checkpoints. Without step 1: one error, "this loop invariant could not be proved on entry", on
  0 <= i < a.Length. Without that invariant: two errors, "index out of range", at a[p] and
  a[q] in the all-pairs invariant. Without the all-pairs invariant, or with the adjacent form
  forall k :: 0 <= k < i ==> a[k] <= a[k + 1] in its place: one error, "a postcondition could not
  be proved on this return path", at the final return true. Without the early return false:
  "this invariant could not be proved to be maintained by the loop" on the all-pairs invariant.
  With index i left out of its range (q < i): that error and the postcondition error.
*/

// BEGIN SPEC
method IsSorted(a: array<int>) returns (b: bool)
  ensures b <==> forall i, j :: 0 <= i < j < a.Length ==> a[i] <= a[j]
// END SPEC
{
  if a.Length == 0 { return true; }
  var i := 0;
  while i + 1 < a.Length
    invariant 0 <= i < a.Length
    invariant forall p, q :: 0 <= p < q <= i ==> a[p] <= a[q]
  {
    if a[i] > a[i + 1] { return false; }
    i := i + 1;
  }
  return true;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. If a[i] > a[i+1] you can return false: (i, i+1) is the bad pair that refutes the spec (R3).
    Return true for the empty array first, so the loop over adjacent pairs can start (R4).
H2. Loop while i + 1 < a.Length with the bound invariant (R4), plus an invariant on the scanned
    prefix in the *all-pairs* form, not the adjacent form (R1). One adjacent fact a[i] <= a[i+1]
    extends it (R2); W1 is the same loop for "all equal".
H3. invariant 0 <= i < a.Length (after if a.Length == 0 { return true; })
    invariant forall p, q :: 0 <= p < q <= i ==> a[p] <= a[q]
*/
