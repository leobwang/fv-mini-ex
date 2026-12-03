// E081 | Insertion point by linear scan | 2-3 min | while, short-circuit guard, sorted precondition, insertion point
// GOAL
//   FirstAtLeast(a, key) returns the insertion point i of key in the sorted array a: the first
//   index whose element is >= key, or a.Length if there is none. The spec states both sides (no
//   -1 "not found"): every a[k] with k < i is < key, every a[k] with k >= i is >= key. a[..] is
//   the sequence of a's elements; Sorted(s) says s[p] <= s[q] for all positions p < q. Integers
//   are unbounded (int). Write one while loop that scans from 0.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · FirstAtLeast
  1. Start at i := 0 and loop while i < a.Length && a[i] < key. The left part is tested
     first, so a[i] is read only when it is in range.                                        R1
  2. Two invariants:
       i stays in range:                  0 <= i <= a.Length                                 R2
       everything scanned is below key:   forall k :: 0 <= k < i ==> …                       W1
         (the second postcondition, read at the current i)
  3. The body is only i := i + 1.
  4. After the loop the guard is false: i == a.Length, or a[i] >= key. On the second exit
     Sorted(a[..]) gives a[k] >= a[i] >= key for every k > i: the third postcondition. The
     verifier does this by itself from the requires; it needs no invariant.                  R2, R3
  Checkpoints. Without the range invariant: "a postcondition could not be proved on this
  return path" on ensures 0 <= i <= a.Length, plus "index out of range" at a[k] in the other
  invariant. Without the everything-scanned invariant: that postcondition error on the second
  ensures. Guard written a[i] < key && i < a.Length: two "index out of range" errors at a[i]
  in the guard, and "cannot prove termination; try supplying a decreases clause for the loop".
  Guard i < a.Length alone: "this invariant could not be proved to be maintained by the loop"
  on the everything-scanned invariant.
*/

// BEGIN SPEC
predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }

method FirstAtLeast(a: array<int>, key: int) returns (i: int)
  requires Sorted(a[..])
  ensures 0 <= i <= a.Length
  ensures forall k :: 0 <= k < i ==> a[k] < key
  ensures forall k :: i <= k < a.Length ==> a[k] >= key
// END SPEC
{
  i := 0;
  while i < a.Length && a[i] < key
    invariant 0 <= i <= a.Length
    invariant forall k :: 0 <= k < i ==> a[k] < key
  {
    i := i + 1;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Scan from the left and stop at the first element that is not below key. The guard may read
    a[i] once i < a.Length has been tested on its left (R1).
H2. Two invariants: the range of i, and "everything before i is < key" (R2, W1). The upper side
    needs no invariant: after the loop a[i] >= key, and Sorted(a[..]) does the rest (R3).
H3. while i < a.Length && a[i] < key
      invariant 0 <= i <= a.Length
      invariant forall k :: 0 <= k < i ==> a[k] < key
*/
