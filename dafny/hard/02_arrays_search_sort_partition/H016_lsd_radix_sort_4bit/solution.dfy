// H016 | LSD radix sort on 4-bit keys | 60-120 min | ghost function, stable filter, induction on a last-element recursion, member vs position facts, forall statement, sorted + multiset, milestones
// GOAL
//   Sort keys x in [0, 16) by LSD (least significant digit first) radix sort in base 4. A key has
//   two base-4 digits, Dig(Lo, x) = x % 4 and Dig(Hi, x) = x / 4, so x == 4 * (x / 4) + x % 4.
//   Bucket(s, d, h) is the subsequence of s, in s's order, of the elements whose digit d is h;
//   one pass Pass(s, d) is Bucket(s, d, 0) + Bucket(s, d, 1) + Bucket(s, d, 2) + Bucket(s, d, 3).
//   InRange(s) says every element of s is in [0, 16); Sorted(s) says any two positions of s are
//   in order.
//   1. DistributePass returns Pass(s, d), computed in ONE scan of s into four bucket accumulators.
//   2. RadixSort returns Pass(Pass(a[..], Lo), Hi) (the Lo pass, then the Hi pass on its result)
//      and proves it sorted and a permutation of a (same multiset). Why it works: a pass keeps
//      each bucket in the order of its input (it is stable), so after the Hi pass each Hi bucket
//      is still sorted by Lo, and inside one Hi bucket that means sorted.
//   Bucket and Pass are ghost functions: specs, invariants, asserts and lemmas may use them, code
//   may not.
//
// GUIDE
//   Entries R1–R6 and W1–W3: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two methods below each have a SKELETON: the order in which those entries are used. The
//   milestones after RadixSort are the lemmas RadixSort's proof is built from.

/* SKELETON · DistributePass
  1. Four accumulators b0, b1, b2, b3, all [] at the start (write `var b0: seq<int> := [];`, or
     one `var b0, b1, b2, b3 := [], [], [], [];`), and one loop: for i := 0 to |s|.          R1
  2. One invariant per accumulator, "bucket h of the part already scanned":
       b0 == Bucket(s[..i], d, 0)      and the same for b1, b2, b3 with 1, 2, 3              R1
  3. In the body, FIRST the unfold step for s[..i + 1] (M020's R3, in R1 here), then
     k := Dig(d, s[i]) and append s[i] to accumulator number k. Test all four values:
     if k == 0 { … } else if k == 1 { … } else if k == 2 { … } else if k == 3 { … }, with NO
     plain else at the end. DistributePass has no InRange requires, so with d == Hi a key
     such as 20 or -3 has a digit outside 0..3; Bucket drops it, so the loop must too.         R1
  4. After the loop: the step that turns s[..|s|] into s, then r := b0 + b1 + b2 + b3.         R1
  Checkpoints. Without the unfold step: four errors "this invariant could not be proved to be
  maintained by the loop", one on each accumulator invariant. Without the step after the loop:
  "a postcondition could not be proved on this return path" on ensures r == Pass(s, d). A plain
  else instead of else if k == 3: "this invariant could not be proved to be maintained by the
  loop" on the b3 invariant only. r := Pass(s, d); is rejected before verification: "a call to
  a ghost function is allowed only in specification contexts".
*/

// BEGIN SPEC
predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }

datatype Digit = Lo | Hi

function Dig(d: Digit, x: int): int {
  match d
  case Lo => x % 4
  case Hi => x / 4
}

predicate InRange(s: seq<int>) { forall i :: 0 <= i < |s| ==> 0 <= s[i] < 16 }

ghost function Bucket(s: seq<int>, d: Digit, h: int): seq<int> {
  if |s| == 0 then []
  else Bucket(s[..|s| - 1], d, h) + (if Dig(d, s[|s| - 1]) == h then [s[|s| - 1]] else [])
}

ghost function Pass(s: seq<int>, d: Digit): seq<int> {
  Bucket(s, d, 0) + Bucket(s, d, 1) + Bucket(s, d, 2) + Bucket(s, d, 3)
}

method DistributePass(s: seq<int>, d: Digit) returns (r: seq<int>)
  ensures r == Pass(s, d)
// END SPEC
{
  var b0, b1, b2, b3 := [], [], [], [];
  for i := 0 to |s|
    invariant b0 == Bucket(s[..i], d, 0)
    invariant b1 == Bucket(s[..i], d, 1)
    invariant b2 == Bucket(s[..i], d, 2)
    invariant b3 == Bucket(s[..i], d, 3)
  {
    // WHY: Bucket(s[..i + 1], d, h) unfolds to Bucket(s[..i], d, h) only after this step
    assert s[..i + 1][..i] == s[..i];
    var k := Dig(d, s[i]);
    if k == 0 { b0 := b0 + [s[i]]; }
    else if k == 1 { b1 := b1 + [s[i]]; }
    else if k == 2 { b2 := b2 + [s[i]]; }
    else if k == 3 { b3 := b3 + [s[i]]; }  // WHY: no plain else: a Hi digit may lie outside 0..3
  }
  assert s[..|s|] == s;  // WHY: the invariants speak of s[..|s|], the ensures of s
  r := b0 + b1 + b2 + b3;
}

/* SKELETON · RadixSort
  1. The code: t := DistributePass(a[..], Lo); then r := DistributePass(t, Hi). Its contract
     gives the first ensures. The other two are facts about the ghost Pass(Pass(a[..], Lo), Hi),
     so they come from one lemma call after the two passes: the milestone RadixCorrect(a[..]).
  2. The milestones below build RadixCorrect, one fact per lemma. Prove them in this order.
     Put the three helpers of your own (BucketMultiset, PassSortedBy, SortedAppend) anywhere
     outside the spec regions, e.g. each just above the milestone that calls it: Dafny does
     not care about declaration order. Every induction below recurses on s' := s[..|s| - 1],
     because Bucket peels off the last element.
     a. BucketMem is given: every element of Bucket(s, d, h) is in s and has digit h. Dafny
        proves it by automatic induction (its body is empty; R2 shows the induction it does).
        Call it to get membership facts about a bucket.                                      R2
     b. BucketSortedBy (stability). For |s| > 0: the recursive call on s', BucketMem(s', d, h),
        then the bridge: an assert that every element x IN Bucket(s', d, h) has Dig(e, x) at
        most the last element's. State it over the members of the bucket (x in …), not over
        its positions: SortedBy talks about positions, BucketMem about members.      R3, W1
     c. PassMultiset. Prove first, as your own lemma BucketMultiset(s, d), that the four
        bucket multisets add up to multiset(s) when every digit Dig(d, s[i]) is in 0..3
        (a requires): induction with the split step s == s' + [s[|s| - 1]]. Then
        PassMultiset is one call (multiset(u + v) splits by itself).                         W2
     d. Your own PassSortedBy(s, d): SortedBy(Pass(s, d), d). Four BucketMem calls, h = 0..3.  R2
     e. BucketSorted (it carries {:induction false}, so stability must come from your call).
        BucketSortedBy(t, Hi, Lo, h) and BucketMem(t, Hi, h); then name the bucket b and prove
        Sorted(b) with a forall statement over 0 <= i < j < |b| whose body mentions b[i] in b
        and b[j] in b. x == 4 * (x / 4) + x % 4 is known by itself.                           R4
     f. GlueBuckets. Your own SortedAppend(a, b): Sorted(a), Sorted(b) and every x in a <= every
        y in b give Sorted(a + b): a forall statement over i < j with a case split. Then
        BucketMem on the four Hi buckets and three SortedAppend calls: b0 and b1, then b0 + b1
        and b2, then b0 + b1 + b2 and b3.                                                R5, W3
     g. RadixCorrect. t := Pass(s, Lo); PassMultiset(s, Lo) and PassSortedBy(s, Lo). InRange(t)
        from the multiset equation (a forall statement, R6); PassMultiset(t, Hi);
        BucketSorted(t, h) for h = 0, 1, 2, 3; GlueBuckets(t). Keep it a list of lemma calls.  R6
  Checkpoints. Without the RadixCorrect call: "a postcondition could not be proved on this
  return path", twice, on ensures Sorted(r) and on the multiset ensures. In BucketSortedBy
  without the bridge: "a postcondition could not be proved on this return path" on its
  ensures; without the BucketMem call: "assertion might not hold" on the bridge. In
  BucketSorted without the BucketSortedBy call, without the BucketMem call or without the
  assert in the forall body, and in SortedAppend without the line if i < |a| <= j { … }:
  "possible violation of postcondition of forall statement" at the forall. In BucketMultiset without the split step: "a postcondition could not be proved" on
  its ensures. In RadixCorrect without the InRange(t) forall: "a
  precondition for this call could not be proved" at PassMultiset(t, Hi); without the assert
  inside it: "possible violation of postcondition of forall statement", twice, at the forall;
  without PassMultiset(t, Hi): "a postcondition could not be proved on this return path" on
  RadixCorrect's multiset ensures.
*/

// BEGIN SPEC
method RadixSort(a: array<int>) returns (r: seq<int>)
  requires InRange(a[..])
  ensures r == Pass(Pass(a[..], Lo), Hi)
  ensures Sorted(r)
  ensures multiset(r) == multiset(a[..])
// END SPEC
{
  var t := DistributePass(a[..], Lo);
  r := DistributePass(t, Hi);
  // WHY: Sorted and multiset are facts about the ghost Pass: only a lemma gives them
  RadixCorrect(a[..]);
}

// ---- milestones ---------------------------------------------------------------------------
// SortedBy(s, e): any two positions of s are in order by digit e. Used by the milestones; yours
// to change.
predicate SortedBy(s: seq<int>, e: Digit) {
  forall i, j :: 0 <= i < j < |s| ==> Dig(e, s[i]) <= Dig(e, s[j])
}

// GIVEN (proved: Dafny's automatic induction does it, so the body is empty on purpose)
lemma BucketMem(s: seq<int>, d: Digit, h: int)
  ensures forall x :: x in Bucket(s, d, h) ==> x in s && Dig(d, x) == h
{
}

// MILESTONE (optional: change or delete)
lemma BucketSortedBy(s: seq<int>, d: Digit, e: Digit, h: int)
  requires SortedBy(s, e)
  ensures SortedBy(Bucket(s, d, h), e)
{
  if |s| > 0 {
    var s' := s[..|s| - 1];
    BucketSortedBy(s', d, e, h);  // WHY: induction hypothesis (Dafny would also add it)
    BucketMem(s', d, h);  // WHY: the elements of Bucket(s', d, h) are elements of s'
    // WHY: the order fact over the members of the bucket: SortedBy speaks of positions,
    // BucketMem of members, and the verifier does not chain the two by itself
    assert forall x :: x in Bucket(s', d, h) ==> Dig(e, x) <= Dig(e, s[|s| - 1]);
  }
}

// The four buckets hold every element of s once, when every digit is in 0..3.
lemma BucketMultiset(s: seq<int>, d: Digit)
  requires forall i :: 0 <= i < |s| ==> 0 <= Dig(d, s[i]) < 4
  ensures multiset(Bucket(s, d, 0)) + multiset(Bucket(s, d, 1)) + multiset(Bucket(s, d, 2))
          + multiset(Bucket(s, d, 3)) == multiset(s)
{
  if |s| > 0 {
    var s' := s[..|s| - 1];
    BucketMultiset(s', d);  // WHY: induction hypothesis (Dafny would also add it)
    assert s == s' + [s[|s| - 1]];  // WHY: splits multiset(s) into multiset(s') + {last}
  }
}

// MILESTONE (optional: change or delete)
lemma PassMultiset(s: seq<int>, d: Digit)
  requires InRange(s)
  ensures multiset(Pass(s, d)) == multiset(s)
{
  BucketMultiset(s, d);  // WHY: InRange(s) gives every Dig(d, s[i]) in 0..3, for Lo and for Hi
}

// Each bucket of a pass has a single digit h, so the pass is sorted by that digit.
lemma PassSortedBy(s: seq<int>, d: Digit)
  ensures SortedBy(Pass(s, d), d)
{
  // WHY: every member of bucket h has digit h, and the buckets come in the order 0, 1, 2, 3
  BucketMem(s, d, 0); BucketMem(s, d, 1); BucketMem(s, d, 2); BucketMem(s, d, 3);
}

// MILESTONE (optional: change or delete)
// {:induction false}: without it, Dafny's own induction on t re-proves stability inside this
// lemma, and BucketSortedBy, the reason the algorithm works, could be skipped.
lemma {:induction false} BucketSorted(t: seq<int>, h: int)
  requires SortedBy(t, Lo)
  ensures Sorted(Bucket(t, Hi, h))
{
  BucketSortedBy(t, Hi, Lo, h);  // WHY: the Hi pass is stable: the bucket keeps t's Lo order
  BucketMem(t, Hi, h);           // WHY: every element of the bucket has x / 4 == h
  var b := Bucket(t, Hi, h);
  forall i, j | 0 <= i < j < |b| ensures b[i] <= b[j] {
    // WHY: mentions the terms BucketMem's `x in Bucket(..)` is used at; then
    // x == 4 * (x / 4) + x % 4 with equal x / 4 finishes it
    assert b[i] in b && b[j] in b;
  }
}

// Two sorted sequences, everything in a below everything in b: the concatenation is sorted.
lemma SortedAppend(a: seq<int>, b: seq<int>)
  requires Sorted(a) && Sorted(b)
  requires forall x, y :: x in a && y in b ==> x <= y
  ensures Sorted(a + b)
{
  var c := a + b;
  forall i, j | 0 <= i < j < |c| ensures c[i] <= c[j] {
    // WHY: only the pairs that straddle the seam need the cross fact, and only there are
    // c[i] in a and c[j] in b true
    if i < |a| <= j { assert c[i] in a && c[j] in b; }
  }
}

// MILESTONE (optional: change or delete)
lemma GlueBuckets(t: seq<int>)
  requires forall h :: 0 <= h < 4 ==> Sorted(Bucket(t, Hi, h))
  ensures Sorted(Pass(t, Hi))
{
  // WHY: bucket h holds only keys with x / 4 == h, so every key of an earlier bucket is smaller
  BucketMem(t, Hi, 0); BucketMem(t, Hi, 1); BucketMem(t, Hi, 2); BucketMem(t, Hi, 3);
  var b0, b1, b2, b3 := Bucket(t, Hi, 0), Bucket(t, Hi, 1), Bucket(t, Hi, 2), Bucket(t, Hi, 3);
  SortedAppend(b0, b1);
  SortedAppend(b0 + b1, b2);
  SortedAppend(b0 + b1 + b2, b3);
}

// MILESTONE (optional: change or delete)
lemma RadixCorrect(s: seq<int>)
  requires InRange(s)
  ensures Sorted(Pass(Pass(s, Lo), Hi))
  ensures multiset(Pass(Pass(s, Lo), Hi)) == multiset(s)
{
  var t := Pass(s, Lo);
  PassMultiset(s, Lo);  // WHY: multiset(t) == multiset(s), used for InRange(t) below
  PassSortedBy(s, Lo);  // WHY: SortedBy(t, Lo), BucketSorted's requires
  forall i | 0 <= i < |t| ensures 0 <= t[i] < 16 {
    assert t[i] in multiset(s);  // WHY: moves t[i] across multiset(t) == multiset(s)
  }
  PassMultiset(t, Hi);  // WHY: needs InRange(t), from the forall just above
  BucketSorted(t, 0); BucketSorted(t, 1); BucketSorted(t, 2); BucketSorted(t, 3);
  GlueBuckets(t);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. DistributePass is R1 with four accumulators instead of two. RadixSort is two DistributePass
    calls and RadixCorrect; the proof is a chain of small lemmas: inductions on s[..|s| - 1]
    (W1, W2), then forall statements over index pairs (R4, R5).
H2. BucketSortedBy is W1: recursive call, BucketMem, and the order fact over the bucket's
    members (R3). PassMultiset goes through BucketMultiset, W2 with four buckets. BucketSorted
    is R4 with base 4. GlueBuckets is W3: SortedAppend (R5) three times. RadixCorrect gets
    InRange(Pass(s, Lo)) from the multiset equation (R6), and stays a list of lemma calls.
H3. Invariants: b0 == Bucket(s[..i], d, 0) (and 1, 2, 3); first in the body:
      assert s[..i + 1][..i] == s[..i];
    Bridge in BucketSortedBy:
      assert forall x :: x in Bucket(s', d, h) ==> Dig(e, x) <= Dig(e, s[|s| - 1]);
    lemma BucketMultiset(s: seq<int>, d: Digit)
      requires forall i :: 0 <= i < |s| ==> 0 <= Dig(d, s[i]) < 4
      ensures multiset(Bucket(s, d, 0)) + multiset(Bucket(s, d, 1)) + multiset(Bucket(s, d, 2))
              + multiset(Bucket(s, d, 3)) == multiset(s)
    lemma SortedAppend(a: seq<int>, b: seq<int>)
      requires Sorted(a) && Sorted(b) && forall x, y :: x in a && y in b ==> x <= y
      ensures Sorted(a + b)
    with body  var c := a + b;  forall i, j | 0 <= i < j < |c| ensures c[i] <= c[j]
                 { if i < |a| <= j { assert c[i] in a && c[j] in b; } }
    BucketSorted, with b := Bucket(t, Hi, h):
      forall i, j | 0 <= i < j < |b| ensures b[i] <= b[j] { assert b[i] in b && b[j] in b; }
    RadixCorrect, with t := Pass(s, Lo):
      forall i | 0 <= i < |t| ensures 0 <= t[i] < 16 { assert t[i] in multiset(s); }
*/
