// H012 | Quicksort | 60-120 min | recursion on array ranges, partition, frames, milestones [R21]
// GOAL
//   Sort the array in place with quicksort (Lomuto partition, recursion on index ranges).
//   Lomuto partition: pivot = the last cell; one left-to-right scan swaps each cell <= pivot into
//   a growing left region; finally swap the pivot to the region's end.
//   The contract asks only for a sorted permutation, so any correct in-place sort passes the check.
//   The milestones give one decomposition with contracts; change or delete them freely.
//
// GUIDE
//   Entries R1–R10: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used, by milestone.

/* SKELETON · QuickSort
  The milestones below (Swap, Partition, PermBound, Combine, QS) are one decomposition; fill them
  in this order. Every range method promises two things: the range is permuted (multiset) and
  the cells outside it are unchanged (frame).                                                  R2
  1. Swap: one simultaneous assignment. For two cells the verifier proves the range multiset
     by itself; a longer shuffle needs the slice spelled out (R1's second step).               R1
  2. Partition: pivot := a[hi - 1], a boundary i := lo, one loop for j := lo to hi - 1.        W1
     Invariants, by role (the exact formulas are H3):
       the boundary i stays between lo and j;
       the scanned cells left of i are <= pivot, those from i to j are > pivot;
       the pivot cell a[hi - 1] still holds pivot;
       the two promises, multiset and frame, carried through the loop.                        R3
     Body: when a[j] <= pivot, Swap(a, i, j, lo, hi) and move i on; Swap's contract is all
     the loop knows about a afterwards. After the loop: Swap(a, i, hi - 1, lo, hi); p := i.   R2
  3. PermBound: a forall statement over x in t whose body gets x in s from R4's step.         R4
  4. Combine: a forall statement over the pairs i < j of L + [pivot] + R, split by where i and
     j fall relative to |L|; name the membership (… in L, … in R) where a bound is needed.    R5
  5. QS, with decreases hi - lo. Return when hi - lo <= 1. Otherwise:                          R6, W2
     a. p := Partition(a, lo, hi); snapshot pivot := a[p], L0 := a[lo..p], R0 := a[p + 1..hi];
        record their bounds (every x in L0 is <= pivot, every x in R0 is > pivot) and
        a[lo..hi] == L0 + [pivot] + R0.                                                        R7, R9
     b. QS(a, lo, p); snapshot L1 := a[lo..p]; PermBound(L0, L1, pivot). The right part was
        not touched: a[p + 1..hi] == R0.                                                       R7, R8
     c. QS(a, p + 1, hi); snapshot R1 := a[p + 1..hi]; PermBound(R0, R1, pivot).              R7, W3
     d. With S := L1 + [pivot] + R1: the left part is still L1 and a[p] is still pivot; the
        range is its left part, a[p] and its right part (R9); so a[lo..hi] == S. Then
        Combine(L1, pivot, R1).                                                               R9
     The slice equalities of a, b and d are expensive together. Write them as
     `assert {:split_here} …;`: the attribute starts a new batch of proof work at that assert,
     with a resource limit of its own (cheatsheet, Traps).
  6. QuickSort: QS(a, 0, a.Length), then equate a[0..a.Length] with a[..], now and in old.   R10
  Checkpoints. Without either R10 step: "a postcondition could not be proved on this return
  path", on QuickSort's multiset ensures. In QS without a[p + 1..hi] == R0 (R8): "a precondition
  for this call could not be proved" at PermBound(R0, R1, pivot) (its multiset requires).
  Without PermBound(L0, L1, pivot): the same error at Combine (its requires on L). Without
  Combine: the postcondition error on Sorted(a[lo..hi]). Without a[lo..hi] == L0 + [pivot] + R0:
  the postcondition error on QS's multiset ensures. Without any {:split_here}: "Verification out
  of resource (QS)". Any one of step d's facts can be missing without an error, but the verifier
  then has to find that part by itself, and may give up.
  Without decreases: "cannot prove termination" at QS(a, p + 1, hi). In Partition without the
  multiset invariant: the postcondition error on the multiset ensures; without the pivot-cell
  invariant: the postcondition error on both region ensures. In PermBound without R4's step, and
  in Combine without the membership asserts: "possible violation of postcondition of forall
  statement".
*/

// BEGIN SPEC
predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }

method QuickSort(a: array<int>)
  modifies a
  ensures Sorted(a[..])
  ensures multiset(a[..]) == multiset(old(a[..]))
// END SPEC
{
  QS(a, 0, a.Length);
  assert a[0..a.Length] == a[..];
  assert old(a[0..a.Length]) == old(a[..]);
}

// MILESTONE (optional: change or delete)
method Swap(a: array<int>, i: int, j: int, ghost lo: int, ghost hi: int)
  requires 0 <= lo <= i < hi <= a.Length && lo <= j < hi
  modifies a
  ensures a[i] == old(a[j]) && a[j] == old(a[i])
  ensures forall k :: 0 <= k < a.Length && k != i && k != j ==> a[k] == old(a[k])
  ensures multiset(a[lo..hi]) == multiset(old(a[lo..hi]))
{
  a[i], a[j] := a[j], a[i];
}

// MILESTONE (optional: change or delete)
method Partition(a: array<int>, lo: int, hi: int) returns (p: int)
  requires 0 <= lo < hi <= a.Length
  modifies a
  ensures lo <= p < hi
  ensures forall k :: lo <= k < p ==> a[k] <= a[p]
  ensures forall k :: p < k < hi ==> a[k] > a[p]
  ensures multiset(a[lo..hi]) == multiset(old(a[lo..hi]))
  ensures forall k :: 0 <= k < lo || hi <= k < a.Length ==> a[k] == old(a[k])
{
  var pivot := a[hi - 1];
  var i := lo;
  for j := lo to hi - 1
    invariant lo <= i <= j
    invariant forall k :: lo <= k < i ==> a[k] <= pivot
    invariant forall k :: i <= k < j ==> a[k] > pivot
    invariant a[hi - 1] == pivot
    invariant multiset(a[lo..hi]) == multiset(old(a[lo..hi]))
    invariant forall k :: 0 <= k < lo || hi <= k < a.Length ==> a[k] == old(a[k])
  {
    if a[j] <= pivot {
      Swap(a, i, j, lo, hi);
      i := i + 1;
    }
  }
  Swap(a, i, hi - 1, lo, hi);
  p := i;
}

// MILESTONE (optional: change or delete)
// A permutation of a seq whose elements are all <= b (or all > b) has the same property.
lemma PermBound(s: seq<int>, t: seq<int>, b: int)
  requires multiset(s) == multiset(t)
  ensures (forall x :: x in s ==> x <= b) ==> (forall x :: x in t ==> x <= b)
  ensures (forall x :: x in s ==> x > b) ==> (forall x :: x in t ==> x > b)
{
  forall x | x in t ensures x in s {
    assert x in multiset(t);
  }
}

// MILESTONE (optional: change or delete)
lemma Combine(L: seq<int>, pivot: int, R: seq<int>)
  requires Sorted(L) && Sorted(R)
  requires forall x :: x in L ==> x <= pivot
  requires forall x :: x in R ==> x > pivot
  ensures Sorted(L + [pivot] + R)
{
  var s := L + [pivot] + R;
  forall i, j | 0 <= i < j < |s| ensures s[i] <= s[j] {
    if j < |L| {
    } else if i > |L| {
    } else {
      if i < |L| { assert s[i] in L; }
      if j > |L| { assert s[j] in R; }
    }
  }
}

// MILESTONE (optional: change or delete)
method QS(a: array<int>, lo: int, hi: int)
  requires 0 <= lo <= hi <= a.Length
  modifies a
  ensures Sorted(a[lo..hi])
  ensures multiset(a[lo..hi]) == multiset(old(a[lo..hi]))
  ensures forall k :: 0 <= k < lo || hi <= k < a.Length ==> a[k] == old(a[k])
  decreases hi - lo
{
  if hi - lo <= 1 { return; }
  var p := Partition(a, lo, hi);
  ghost var pivot := a[p];
  ghost var L0, R0 := a[lo..p], a[p + 1..hi];
  assert forall x :: x in L0 ==> x <= pivot;
  assert forall x :: x in R0 ==> x > pivot;
  // WHY {:split_here}: a slice equality is expensive here; each split starts a new batch of proof
  // work with its own resource limit. In one batch, QS runs out of resource.
  assert {:split_here} a[lo..hi] == L0 + [pivot] + R0;

  QS(a, lo, p);
  ghost var L1 := a[lo..p];
  PermBound(L0, L1, pivot);
  assert {:split_here} a[p + 1..hi] == R0;

  QS(a, p + 1, hi);
  ghost var R1 := a[p + 1..hi];
  PermBound(R0, R1, pivot);

  // WHY: the parts first, then the whole range (R9): one small slice equality at a time.
  ghost var S := L1 + [pivot] + R1;
  assert {:split_here} a[lo..p] == L1;
  assert a[p] == pivot;
  assert {:split_here} a[lo..hi] == a[lo..p] + [a[p]] + a[p + 1..hi];
  assert {:split_here} a[lo..hi] == S;
  Combine(L1, pivot, R1);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. QS(a, lo, hi) sorts the range [lo, hi) and leaves everything else alone (R2). Partition puts
    the pivot at p with smaller-or-equal elements left and larger ones right; its loop is shaped
    like W1's.
H2. Contracts are the whole game: every method promises the range is a permutation AND the
    outside is unchanged (R2), and loops carry both as invariants (R3). In QS, save the slices in
    ghost variables before each recursive call (R7); afterwards PermBound (R4 inside a forall
    statement) shows the left part is still <= pivot and the right part still > pivot, the
    untouched part equals its snapshot (R8), and Combine (R5: cases on where i and j fall) glues
    the pieces once a[lo..hi] is rebuilt as L1 + [pivot] + R1 (R9). QuickSort itself needs R10.
H3. Partition loop (j from lo to hi - 1, pivot = a[hi - 1]):
      invariant lo <= i <= j
      invariant forall k :: lo <= k < i ==> a[k] <= pivot
      invariant forall k :: i <= k < j ==> a[k] > pivot
      invariant a[hi - 1] == pivot   (+ multiset and frame, as in R3)
    End of QS, with S := L1 + [pivot] + R1: assert {:split_here} a[lo..p] == L1; a[p] == pivot;
    assert {:split_here} a[lo..hi] == a[lo..p] + [a[p]] + a[p + 1..hi]; and
    assert {:split_here} a[lo..hi] == S;
*/
