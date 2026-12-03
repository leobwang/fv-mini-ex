// H010 | Merge sort | 30-60 min | recursion on seq, merge, multiset, milestones [R20]
// GOAL
//   Implement merge sort on sequences: the result is sorted and a permutation of the input.
//   Merge is M028 again (reuse it); the new part is the recursion and its permutation proof.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · MergeSort
  1. Base case: an input of length 0 or 1 is already sorted, so return it. It must catch length 1
     too: for |s| == 1 one of the halves below is as long as s itself.                       R1
  2. Split at mid := |s| / 2 and sort both halves by recursive calls. Each call gives you
     Sorted and the multiset fact for its half.                                               R1
  3. The permutation part of the proof: one extensionality step saying that s is its two halves
     concatenated, as in R2 (the milestone MultisetSplit packages the same step).              R2
  4. Combine the two sorted halves with the milestone Merge below. Its contract is all MergeSort
     needs; the work is Merge's loop:
       two indices, i into a and j into b; c starts empty. Loop while either sequence has
       elements left; that guard has two counters, so give the loop a decreases.             R3
       Invariants:
         i and j stay in range                       0 <= i <= |a| && 0 <= j <= |b|
         c is sorted                                 Sorted(c)
         c holds exactly what was taken so far       multiset(c) == multiset(a[..i]) + …      R4
         every element of c is <= the next element of a (when a has one), and the same for b:
                                                     forall k :: … ==> c[k] <= a[i]           R5
       Body: append the smaller head (a[i] when b is used up or a[i] <= b[j], else b[j]) and
       advance its index; just before, the growing-prefix step for that sequence.            R4
       After the loop: a[..|a|] is a and b[..|b|] is b.                                       R4
  Checkpoints. Without step 3: "a postcondition could not be proved on this return path" on
  `ensures multiset(r) == multiset(s)`. A base case for length 0 only: "decreases clause might not
  decrease" at the call on s[mid..]. In Merge: without the decreases, "cannot prove termination;
  try supplying a decreases clause for the loop". Without either bound invariant of step 4: "this
  invariant could not be proved to be maintained by the loop" on Sorted(c). Without one of the
  growing-prefix steps: the same error on the multiset invariant. Without the step after the
  loop: "a postcondition could not be proved" on `ensures multiset(c) == multiset(a) + multiset(b)`.
*/

// BEGIN SPEC
predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }

method MergeSort(s: seq<int>) returns (r: seq<int>)
  ensures Sorted(r)
  ensures multiset(r) == multiset(s)
  decreases |s|
// END SPEC
{
  if |s| <= 1 { return s; }
  var mid := |s| / 2;
  var left := MergeSort(s[..mid]);
  var right := MergeSort(s[mid..]);
  assert s == s[..mid] + s[mid..];
  r := Merge(left, right);
}

// MILESTONE (optional: change or delete)
method Merge(a: seq<int>, b: seq<int>) returns (c: seq<int>)
  requires Sorted(a) && Sorted(b)
  ensures Sorted(c)
  ensures multiset(c) == multiset(a) + multiset(b)
{
  var i, j := 0, 0;
  c := [];
  while i < |a| || j < |b|
    invariant 0 <= i <= |a| && 0 <= j <= |b|
    invariant Sorted(c)
    invariant multiset(c) == multiset(a[..i]) + multiset(b[..j])
    invariant forall k :: 0 <= k < |c| && i < |a| ==> c[k] <= a[i]
    invariant forall k :: 0 <= k < |c| && j < |b| ==> c[k] <= b[j]
    decreases |a| - i + |b| - j
  {
    if j == |b| || (i < |a| && a[i] <= b[j]) {
      assert a[..i + 1] == a[..i] + [a[i]];
      c := c + [a[i]];
      i := i + 1;
    } else {
      assert b[..j + 1] == b[..j] + [b[j]];
      c := c + [b[j]];
      j := j + 1;
    }
  }
  assert a[..|a|] == a && b[..|b|] == b;
}

// MILESTONE (optional: change or delete)
lemma MultisetSplit(s: seq<int>, k: int)
  requires 0 <= k <= |s|
  ensures multiset(s) == multiset(s[..k]) + multiset(s[k..])
{
  assert s == s[..k] + s[k..];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Base case |s| <= 1 (R1). Otherwise split at |s| / 2, sort both halves recursively, and merge.
    W1 has the same shape with a different combining step.
H2. The permutation proof in MergeSort is one R2 step: s == s[..mid] + s[mid..]. All the work is
    in Merge: a two-pointer loop that always appends the smaller head, with a decreases for two
    counters (R3), a multiset invariant kept by growing-prefix steps (R4), and bound invariants
    that keep Sorted(c) (R5). W2 combines R4 and R5 on one sequence.
H3. Merge invariants: Sorted(c); multiset(c) == multiset(a[..i]) + multiset(b[..j]);
    forall k :: 0 <= k < |c| && i < |a| ==> c[k] <= a[i]  (same for b, j);
    decreases |a| - i + |b| - j
*/
