// E080 | Index of the minimum of a suffix | 2-3 min | for loop, argmin, index invariant, suffix range
// GOAL
//   For an int array a and a start index lo (0 <= lo < a.Length), return a position m of a smallest
//   element of the suffix a[lo], …, a[a.Length - 1]: lo <= m < a.Length and a[m] <= a[k] for every
//   such k (any one if there are ties). Values are unbounded int. Selection sort reuses this contract.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · MinIndex
  1. The first candidate is the suffix's first element: m := lo. Then scan the rest,
     for j := lo + 1 to a.Length (the requires gives lo + 1 <= a.Length).                     R1
  2. Two invariants, in this order:
       m is a position in the scanned part [lo, j):   lo <= m < …                              R2
       a[m] is at most every scanned element:         forall k :: lo <= k < j ==> …            R3
         (the second ensures, with the bound a.Length replaced by j)
  3. In the body: when a[j] is smaller than a[m], move m to j.                                 R3
  4. After the loop both invariants hold at j = a.Length: they are the two ensures.            R1
  Checkpoints. Without the range invariant: "index out of range" on a[m], in the forall
  invariant and in the body, and "a postcondition could not be proved on this return path"
  twice, on the first ensures. With the two invariants in the other order: one error, "index out
  of range", on the forall invariant. Without the forall invariant: the postcondition error on
  the second ensures. Starting the scan at j := lo (or 0): "this loop invariant could not be
  proved on entry", on the range invariant.
*/

// BEGIN SPEC
method MinIndex(a: array<int>, lo: int) returns (m: int)
  requires 0 <= lo < a.Length
  ensures lo <= m < a.Length
  ensures forall k :: lo <= k < a.Length ==> a[m] <= a[k]
// END SPEC
{
  m := lo;
  for j := lo + 1 to a.Length
    invariant lo <= m < j
    invariant forall k :: lo <= k < j ==> a[m] <= a[k]
  {
    if a[j] < a[m] { m := j; }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start with m := lo, the suffix's first element, and scan j from lo + 1 (R1). m is a position,
    so it needs a range invariant before a[m] may appear anywhere in the loop (R2).
H2. Two invariants, range first: m lies in [lo, j), and a[m] is at most every a[k] with
    lo <= k < j (R2, R3). In the body, move m to j when a[j] < a[m]; the verifier chains the
    comparisons for the elements scanned earlier (R3).
H3. invariant lo <= m < j      invariant forall k :: lo <= k < j ==> a[m] <= a[k]
*/
