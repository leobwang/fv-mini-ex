// M026 | Two-sum on a sorted array | 15-20 min | two pointers, pair invariant
// GOAL
//   Find i < j with a[i] + a[j] == target in a sorted (non-decreasing) array, moving two
//   pointers inward; or report found == false, which must then mean no pair p < q has that sum.
//   `:|` is banned: `found := exists p, q :: …` compiles, and `i, j :| …` would then pick the
//   pair with no loop at all.
// BANNED: :|
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · TwoSum
  1. Two pointers at the ends: lo, hi := 0, a.Length - 1, and one loop while lo < hi.          R2
     A guard `if a.Length < 2 { return false, 0, 0; }` first is optional only with the bounds
     invariant `lo <= hi + 1` (or no lo/hi relation at all). R2's `lo <= hi` needs the guard:
     for a.Length == 0 the start is lo = 0, hi = -1.
  2. Two invariants:
       the pointers stay in the array:   bounds on lo and hi (hi < a.Length is the one needed;   R2
                                         a lo/hi relation must hold at the start, see step 1)
       every pair already ruled out:     forall p, q :: 0 <= p < q < a.Length && (…) ==> …      R3
         (… = "p or q lies outside the window [lo, hi]"; the pair version of R3, as in W1)
  3. In the body, compare a[lo] + a[hi] with target:
       equal:   return true, lo, hi (all three outputs at once).                                R1
       smaller: lo pairs with nothing in the window, since a[q] <= a[hi] for q <= hi: lo + 1.   R4
       larger:  hi pairs with nothing in the window, since a[p] >= a[lo] for p >= lo: hi - 1.   R4
  4. After the loop return false, 0, 0. Now lo >= hi, so every pair p < q has p < lo or
     q > hi, and the pair invariant is the second postcondition.                                R1, R3
  Checkpoints. Without the bounds invariant: two errors "index out of range", at a[lo] and a[hi]
  in the body. Without the pair invariant: "a postcondition could not be proved on this return
  path" at return false, 0, 0, for the `!found` postcondition. Moving the wrong pointer (hi when
  the sum is too small): "this invariant could not be proved to be maintained by the loop", on
  the pair invariant. Deleting the a.Length < 2 guard or `decreases hi - lo` still verifies.
  Deleting the guard with `lo <= hi` in place of `lo <= hi + 1`: "this loop invariant could
  not be proved on entry", on `lo <= hi` (with the guard kept, that version verifies).
*/

// BEGIN SPEC
method TwoSum(a: array<int>, target: int) returns (found: bool, i: int, j: int)
  requires forall p, q :: 0 <= p < q < a.Length ==> a[p] <= a[q]
  ensures found ==> 0 <= i < j < a.Length && a[i] + a[j] == target
  ensures !found ==> forall p, q :: 0 <= p < q < a.Length ==> a[p] + a[q] != target
// END SPEC
{
  if a.Length < 2 { return false, 0, 0; }
  var lo, hi := 0, a.Length - 1;
  while lo < hi
    invariant 0 <= lo && hi < a.Length && lo <= hi + 1
    invariant forall p, q :: 0 <= p < q < a.Length && (p < lo || q > hi) ==> a[p] + a[q] != target
    decreases hi - lo
  {
    var s := a[lo] + a[hi];
    if s == target {
      return true, lo, hi;
    } else if s < target {
      lo := lo + 1;
    } else {
      hi := hi - 1;
    }
  }
  return false, 0, 0;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compare a[lo] + a[hi] with the target: equal, return all three outputs at once (R1);
    otherwise one of the two pointers can always move, because the array is sorted (R4).
H2. Two pointers in a while loop with a bounds invariant (R2), plus an elimination invariant over
    pairs (R3, as W1 does for two arrays): every pair that uses an index outside [lo, hi] has
    been ruled out. At exit lo >= hi, so every pair p < q uses such an index.
H3. invariant 0 <= lo && hi < a.Length && lo <= hi + 1
    invariant forall p, q :: 0 <= p < q < a.Length && (p < lo || q > hi) ==> a[p] + a[q] != target
*/
