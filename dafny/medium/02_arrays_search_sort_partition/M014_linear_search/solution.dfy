// M014 | Linear search | 5-8 min | array, loop, first occurrence [R04]
// GOAL
//   Return the index of the FIRST occurrence of key in a, or -1 if key does not occur.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · LinearSearch
  1. An index i from 0 and one loop `while i < a.Length`.                                      R1
  2. Two invariants:
       i stays inside the array (the bound):     0 <= i <= a.Length                            R1
       no element scanned so far is key:         forall j :: 0 <= j < i ==> …                  R2
         (the "first" part of the second postcondition, with idx replaced by i)
  3. In the body: if a[i] is key, return i at once; otherwise step on to i + 1.                R3
  4. After the loop, i == a.Length (R1), so the second invariant is about the whole array, and
     the verifier reads it as key !in a[..] (R4). Return -1.                                    R4
  Checkpoints. Without the bound invariant: one error, "index out of range", on a[j] in the
  second invariant. Without the second invariant: two errors, "a postcondition could not be
  proved on this return path", at `return i` (the second ensures) and at `return -1` (the third).
  Without the early return, or with `idx := i` in its place: one error, "this invariant could
  not be proved to be maintained by the loop", on the second invariant.
*/

// BEGIN SPEC
method LinearSearch(a: array<int>, key: int) returns (idx: int)
  ensures -1 <= idx < a.Length
  ensures idx >= 0 ==> a[idx] == key && forall j :: 0 <= j < idx ==> a[j] != key
  ensures idx == -1 ==> key !in a[..]
// END SPEC
{
  var i := 0;
  while i < a.Length
    invariant 0 <= i <= a.Length
    invariant forall j :: 0 <= j < i ==> a[j] != key
  {
    if a[i] == key { return i; }
    i := i + 1;
  }
  return -1;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Scan left to right (R1) and return at the first hit (R3). W1 in the guide has the same shape
    with a different test and a bool answer.
H2. One invariant gives both "first" and "not found": no element scanned so far is key (R2). With
    the bound (R1) it covers the whole array after the loop, which is key !in a[..] (R4).
H3. invariant 0 <= i <= a.Length   invariant forall j :: 0 <= j < i ==> a[j] != key
*/
