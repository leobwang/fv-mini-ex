// M028 | Merge two sorted sequences | 15-20 min | multiset, sortedness invariants [R15]
// GOAL
//   Merge two sorted sequences into one sorted sequence with the same elements.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Merge
  1. Two indices, i into a and j into b, both 0; c starts empty. Loop while either sequence
     still has elements left. That guard has two counters, so the loop needs a decreases:
     what is left of a plus what is left of b.                                              R1
  2. Invariants:
       i and j stay in range                      0 <= i <= |a| && 0 <= j <= |b|
       c is sorted                                Sorted(c)
       c holds exactly what was taken so far      multiset(c) == multiset(a[..i]) + …        R2
       every element of c is <= the next element of a, and the same for b: two bound
       invariants, each guarded by its index (it names a[i], which is gone at i == |a|)  R3, R4
  3. In the body: take from a when b is used up or a[i] <= b[j], else from b. Append the taken
     element to c (c := c + [x]) and advance its index. Just before, the growing-prefix step
     for that sequence.                                                                     R2
  4. After the loop: a[..|a|] is a and b[..|b|] is b.                                       R2
  Checkpoints. Without the decreases: "cannot prove termination; try supplying a decreases
  clause for the loop". Without either bound invariant: "this invariant could not be proved to
  be maintained by the loop" on Sorted(c). A bound invariant without its guard: "index out of
  range" and the same "not maintained" error, both on that invariant. Without one of the
  growing-prefix steps: "not maintained" on the multiset invariant. Without the step after the
  loop (or either half of it): "a postcondition could not be proved on this return path" on
  `ensures multiset(c) == multiset(a) + multiset(b)`.
*/

// BEGIN SPEC
predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }

method Merge(a: seq<int>, b: seq<int>) returns (c: seq<int>)
  requires Sorted(a) && Sorted(b)
  ensures Sorted(c)
  ensures multiset(c) == multiset(a) + multiset(b)
// END SPEC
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

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A two-pointer loop: take from a when b is used up or a[i] <= b[j], else from b. Its guard has
    two counters, so give it a decreases (R1).
H2. Invariants: both indices in range; Sorted(c); multiset(c) == multiset(a[..i]) + multiset(b[..j]),
    kept by the R2 step in each branch; and the bound invariants of R3, guarded as in R4: every c[k]
    is <= a[i] (when i < |a|) and <= b[j] (when j < |b|). Measure: |a| - i + |b| - j. After the
    loop, the R2 full-prefix step for both sequences.
H3. invariant forall k :: 0 <= k < |c| && i < |a| ==> c[k] <= a[i]   (same for b, j)
    (in the a-branch: assert a[..i + 1] == a[..i] + [a[i]];  after the loop:
    assert a[..|a|] == a && b[..|b|] == b;)
*/
