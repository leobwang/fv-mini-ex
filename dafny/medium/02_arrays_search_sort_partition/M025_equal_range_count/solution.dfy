// M025 | Equal range and multiplicity | 10-15 min | multiset multiplicity, sequence split, lemma by induction, two calls, sorted precondition
// GOAL
//   a is sorted: Sorted(s) says s[p] <= s[q] for all positions p < q, and a[..] is the sequence
//   of a's elements. Integers are unbounded (int). multiset(s)[x] is the multiplicity of x in s:
//   the number of positions of s that hold x.
//   LowerBound(a, key) is E081's insertion point under another name: the first index whose
//   element is >= key, or a.Length if there is none. Fill its body first.
//   EqualRange(a, key) returns the run [lo, hi) of positions holding key: every element before
//   lo is < key, every element in [lo, hi) is == key, every element from hi on is > key, and the
//   run's length hi - lo is multiset(a[..])[key]. Build it from two calls of LowerBound and no
//   new loop; the count needs a lemma of your own, proved by induction.
//
// GUIDE
//   Entries R1–R4 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The methods below have SKELETONs: the order in which those entries are used.

/* SKELETON · LowerBound
  1. The contract is E081's FirstAtLeast, renamed. Paste E081's scan: i := 0, the guard
     i < a.Length && a[i] < key (range test on the left), the invariants 0 <= i <= a.Length and
     "everything before i is < key", the body i := i + 1. The guide's FirstAtMost is the same
     loop on a non-increasing array. A binary search (M023's window) also meets the contract.  E081
  Checkpoints. Empty body: four "a postcondition could not be proved on this return path"
  errors (two on 0 <= i <= a.Length, one on each forall) and "out-parameter 'i' … might be
  uninitialized". The loop without its two invariants: the postcondition error on
  0 <= i <= a.Length (at i <= a.Length) and on the first forall.
*/

// BEGIN SPEC
predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }

method LowerBound(a: array<int>, key: int) returns (i: int)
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

/* SKELETON · EqualRange
  1. Two calls: lo := LowerBound(a, key); hi := LowerBound(a, key + 1);. On integers
     "a[k] >= key + 1" is "a[k] > key", and ">= key but not >= key + 1" is "== key", so the
     three forall postconditions follow from the two calls with no step.                     R4
  2. lo <= hi is NOT known: each call's ensures speaks only about its own result. One step, by
     contradiction at one element: if hi < lo { assert …; }, naming a[hi], which is then left
     of lo and also from hi on.                                                               R4
  3. Split the whole array at lo and hi with one extensionality assert,
     a[..] == a[..lo] + a[lo..hi] + a[hi..]. Afterwards multiset(a[..])[key] is the sum of the
     three pieces' counts. Put it AFTER step 2: the slice a[lo..hi] needs lo <= hi.           R2
  4. a[..lo] and a[hi..] hold no key, so they count 0 by themselves: no step.                 R1
  5. Every element of a[lo..hi] is key. Write a helper lemma: if every element of s is v,
     then multiset(s)[v] == |s|. It goes outside the spec regions, after EqualRange's body (at
     the end of the file, before the HINTS). Prove it by induction, peeling off the last
     element: R3 with one value instead of two. Call it on a[lo..hi] after the split.         R3
  Checkpoints. Only the two calls: "a postcondition could not be proved on this return path"
  twice, on ensures 0 <= lo <= hi <= a.Length and on ensures hi - lo == multiset(a[..])[key].
  Without step 2: "upper bound below lower bound or above length of array" at a[lo..hi] in the
  step-3 assert. Without step 3, or without the step-5 call: the postcondition error on
  ensures hi - lo == multiset(a[..])[key]. A lemma with an empty body, or without its split
  of s, or without its recursive call: the postcondition error on the lemma's own ensures.
*/

// BEGIN SPEC
method EqualRange(a: array<int>, key: int) returns (lo: int, hi: int)
  requires Sorted(a[..])
  ensures 0 <= lo <= hi <= a.Length
  ensures forall k :: 0 <= k < lo ==> a[k] < key
  ensures forall k :: lo <= k < hi ==> a[k] == key
  ensures forall k :: hi <= k < a.Length ==> a[k] > key
  ensures hi - lo == multiset(a[..])[key]
// END SPEC
{
  lo := LowerBound(a, key);
  hi := LowerBound(a, key + 1);
  // WHY: the two calls' ensures are unrelated; a[hi] would be both < key and >= key + 1.
  if hi < lo { assert a[hi] >= key + 1; }
  // WHY: multiset(u + v) splits only on a sequence written as a sum.
  assert a[..] == a[..lo] + a[lo..hi] + a[hi..];
  // WHY: the count of a constant run needs induction; the verifier does not do it by itself.
  ConstRun(a[lo..hi], key);
}

lemma ConstRun(s: seq<int>, v: int)
  requires forall k :: 0 <= k < |s| ==> s[k] == v
  ensures multiset(s)[v] == |s|
{
  if |s| > 0 {
    // WHY: so that multiset(s) splits into multiset(s[..|s| - 1]) + multiset([last]).
    assert s == s[..|s| - 1] + [s[|s| - 1]];
    ConstRun(s[..|s| - 1], v);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. LowerBound: paste E081's loop. EqualRange is two insertion points, one for key and one for
    key + 1. What is left is to prove the two results are in order (R4) and that the run counts
    key exactly hi - lo times (R1–R3). W1 does both on a non-increasing array: the exercise is
    W1 mirrored, with one value in the band instead of two.
H2. Order: one assert at a[hi] inside if hi < lo (R4). Count: split a[..] at lo and hi (R2); the
    outer pieces count 0 (R1); a lemma by induction on s counts a constant run (R3), called on
    a[lo..hi].
H3. Order (step 2): if hi < lo { assert a[hi] >= key + 1; }
    Count (step 5), the lemma's statement; its proof is R3_two's with one value:
      lemma ConstRun(s: seq<int>, v: int)
        requires forall k :: 0 <= k < |s| ==> s[k] == v
        ensures multiset(s)[v] == |s|
*/
