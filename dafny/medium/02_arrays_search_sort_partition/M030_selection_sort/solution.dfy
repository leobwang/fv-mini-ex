// M030 | Selection sort | 10-15 min | selection sort, helper call in a loop, cross-partition invariant, sorted prefix, swap, sorted + multiset
// GOAL
//   Sort the int array a in place by selection: for each position i from the left, find a
//   smallest element of the rest a[i], …, a[a.Length - 1] with MinIndex and swap it into position
//   i. Sorted(s) says s[p] <= s[q] for every pair of positions p < q; multiset(a[..]) ==
//   multiset(old(a[..])) says a holds the same elements as before (a permutation). MinIndex(a, lo)
//   returns a position m of a smallest element of a[lo], …, a[a.Length - 1] (E079's contract,
//   unchanged); its body is yours too. Values are unbounded int. The check does not see
//   which sort you use: any correct in-place sort passes SelectionSort.
//
// GUIDE
//   Entries R1–R3 and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method below has a SKELETON: the order in which those entries are used.

/* SKELETON · MinIndex
  E079's exercise, unchanged (the tags are E079's guide entries). The guide's MinBefore is a
  different scan (over a prefix, from the right), not this one.
  1. The first candidate is the suffix's first element: m := lo. Then scan the rest,
     for j := lo + 1 to a.Length (the requires gives lo + 1 <= a.Length).                E079 R1
  2. Two invariants, in this order (the second reads a[m], so m's range comes FIRST):
       m is a position in the scanned part [lo, j):   lo <= m < …                         E079 R2
       a[m] is at most every scanned element:         forall k :: lo <= k < j ==> …       E079 R3
  3. In the body: when a[j] is smaller than a[m], move m to j.                            E079 R3
  Checkpoints. Without the forall invariant: one error, "a postcondition could not be proved
  on this return path", on the second ensures. With the two invariants in the other order:
  one error, "index out of range", on a[m] in the forall invariant.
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
    invariant lo <= m < j  // WHY: first, so the next invariant may read a[m]
    invariant forall k :: lo <= k < j ==> a[m] <= a[k]
  {
    if a[j] < a[m] { m := j; }
  }
}

/* SKELETON · SelectionSort
  1. One loop over the positions: for i := 0 to a.Length. In the body i < a.Length, which is
     MinIndex's requires at lo = i.                                                           W1
  2. Three invariants (any order works: none reads an index another one bounds):
       the done part is sorted:          Sorted(a[..i])                                       R2
       the done part is at most the      forall p, q :: 0 <= p < i <= q < a.Length ==> …      R2, R3
       rest (the cross invariant):
       a is still a permutation:         multiset(a[..]) == multiset(old(a[..]))  (M029)      W1
  3. In the body: var m := MinIndex(a, i);. Only MinIndex's two ensures are new after the
     call; MinIndex has no modifies, so the three invariants still hold.                      R1
  4. Swap a[i] and a[m] in ONE parallel assignment (m may equal i). The new a[i] is at most
     the whole rest (MinIndex's second ensures): that extends the cross invariant to i + 1
     (R3), and the cross invariant at q = i extends the sorted prefix (R2).                   R2, R3
  5. After the loop, Sorted(a[..i]) at i = a.Length is the first ensures; no extra step.     W1
  Checkpoints. Without the cross invariant: one error, "this invariant could not be proved to
  be maintained by the loop", on Sorted(a[..i]), with "this proposition could not be proved"
  inside Sorted. Without Sorted(a[..i]): "a postcondition could not be proved on this return
  path", on ensures Sorted(a[..]), with the same related location inside Sorted. Without the
  multiset invariant: the postcondition error on the multiset ensures. Without the swap: the "maintained" error on the cross invariant. A
  sequential swap (a[i] := a[m]; a[m] := a[i];): the "maintained" error on the multiset
  invariant only. for i := 0 to a.Length - 1: "lower bound must not exceed upper bound", on the
  loop (a.Length - 1 is -1 for an empty array).
*/

// BEGIN SPEC
predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }

method SelectionSort(a: array<int>)
  modifies a
  ensures Sorted(a[..])
  ensures multiset(a[..]) == multiset(old(a[..]))
// END SPEC
{
  for i := 0 to a.Length  // WHY: not a.Length - 1, which is -1 for an empty array
    invariant Sorted(a[..i])
    // WHY: the cross invariant makes the prefix final: at q = i it lets a[i] extend the prefix
    invariant forall p, q :: 0 <= p < i <= q < a.Length ==> a[p] <= a[q]
    invariant multiset(a[..]) == multiset(old(a[..]))
  {
    var m := MinIndex(a, i);  // WHY: no modifies in MinIndex, so the invariants survive the call
    a[i], a[m] := a[m], a[i];  // WHY: one parallel swap keeps the multiset (m may equal i)
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. MinIndex is E079 again. SelectionSort: one loop over i. After step i, positions 0 … i hold
    the i + 1 smallest elements in order. Besides the order of the done part, what must you know
    about it so that the next element fits after it (R2)?
H2. Three invariants: the sorted prefix, the cross invariant "every element of a[..i] is <= every
    element of a[i..]" (R2, R3), and the multiset (M029). Body: call MinIndex (R1), then one
    parallel swap of a[i] and a[m]. It is W1 turned around: the done part is a prefix that grows
    to the right, ascending, with the minimum of the suffix swapped into position i.
H3. invariant Sorted(a[..i])
    invariant forall p, q :: 0 <= p < i <= q < a.Length ==> a[p] <= a[q]
    invariant multiset(a[..]) == multiset(old(a[..]))
    body: var m := MinIndex(a, i);  a[i], a[m] := a[m], a[i];
*/
