// H015 | Counting sort | 35-60 min | counting sort, count array, ghost count function, multiset multiplicity, multiplicity-shaped invariant, helper call in a loop, lemma by induction, forall statement, multiset extensionality, initializer lambda, sorted + multiset, milestones
// GOAL
//   Sort by counting. Every key of the int array a lies in [0, K), with K: nat a parameter.
//   Count(s, v) is how many times v occurs in the sequence s, defined by peeling off the LAST
//   element. It is ghost: specs, invariants, asserts and lemmas may use it, compiled code may
//   not, so c cannot be filled by evaluating it. CountPhase returns a fresh count array c with
//   c[v] = Count(a[..], v) for every v in [0, K).
//   multiset(s)[x] is the MULTIPLICITY of x in s: how many times x occurs in s (0 if never).
//   Emit turns counts back into data: r holds exactly c[v] copies of each v in [0, c.Length),
//   nothing else, in ascending order. Emit sees only the counts, so a comparison sort cannot
//   stand in for it.
//   CountingSort returns a fresh array b with the length of a that is sorted AND a permutation
//   of a: Sorted(s) says s[p] <= s[q] for every pair of positions p < q, and
//   multiset(b[..]) == multiset(a[..]) says b holds the same elements as a, each as often. Its
//   contract is the generic sort spec and does not force CountPhase + Emit; composing them is
//   the intended solution, and the two are checked on their own contracts. Count and
//   multiset(..)[v] are the same numbers, but the verifier must be shown that by an induction.
//   Values are unbounded int. The milestones below suggest one decomposition; change or delete
//   them freely.
//
// GUIDE
//   Entries R1–R6 and W1–W3, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method below has a SKELETON: the order in which those entries are used.

/* SKELETON · CountPhase
  W1 mirrored: the guide's Tally peels the FIRST element and tallies from the right; Count peels
  the LAST element and you count from the left.
  1. Allocate the counts with every cell known to be 0: c := new nat[K](…) with an
     initializer lambda. new nat[K] alone leaves the cells unknown.                          R1
  2. One loop, for i := 0 to a.Length. In the body add 1 to the count of a[i]:
     c[a[i]] := c[a[i]] + 1 (the requires gives 0 <= a[i] < K, so the index is in range).    W1
  3. One invariant, the counts of the part already scanned:
       forall v :: 0 <= v < K ==> c[v] == Count(…, v)                                        W1
  4. First in the body, M020's R3 step: assert a[..i + 1][..i] == a[..i];. Count peels the
     last element, so Count(a[..i + 1], v) unfolds to Count(a[..i + 1][..i], v) plus a[i]'s
     share; the assert turns that into Count(a[..i], v). (W1 needs no such step: Tally peels
     the first element, and on a suffix it unfolds by itself.)
  5. After the loop the invariant is about a[..a.Length]; the R2 step makes it a[..].        R2
  Checkpoints. Without the step-4 assert: "this invariant could not be proved to be maintained
  by the loop", on the invariant. Without the R2 step: "a postcondition could not be proved on
  this return path", on the ensures c[v] == Count(a[..], v). Without the invariant: the same
  postcondition error. With c := new nat[K]; (no lambda): "this loop invariant could not be
  proved on entry", on the invariant. With Count(a[..], v) in an initializer lambda: rejected
  before verification, "a call to a ghost function is allowed only in specification contexts".
*/

// BEGIN SPEC
ghost function Count(s: seq<int>, v: int): nat
{
  if |s| == 0 then 0 else Count(s[..|s| - 1], v) + (if s[|s| - 1] == v then 1 else 0)
}

method CountPhase(a: array<int>, K: nat) returns (c: array<nat>)
  requires forall i :: 0 <= i < a.Length ==> 0 <= a[i] < K
  ensures fresh(c) && c.Length == K
  ensures forall v :: 0 <= v < K ==> c[v] == Count(a[..], v)
// END SPEC
{
  c := new nat[K](v => 0);          // WHY: without the lambda the cells' values are unknown (R1)
  for i := 0 to a.Length
    invariant forall v :: 0 <= v < K ==> c[v] == Count(a[..i], v)
  {
    assert a[..i + 1][..i] == a[..i];   // WHY: lets Count(a[..i + 1], v) unfold to Count(a[..i], v)
    c[a[i]] := c[a[i]] + 1;
  }
  assert a[..a.Length] == a[..];    // WHY: the invariant ends at a[..a.Length], the ensures says a[..] (R2)
}

/* SKELETON · Emit
  W3 mirrored, with W2 mirrored as the milestone EmitRun (after Emit's body): values go up
  from 0, and each run of copies is appended after smaller values.
  1. r := []; one loop, for v := 0 to c.Length, whose body is one call:
     r := EmitRun(r, v, c[v]);. The caller sees only EmitRun's contract (H009 R1).            W3
  2. Three invariants, about the values 0 … v - 1 already emitted. List them in any order:
     none needs another to be well-formed.
       r is sorted:                       Sorted(r)                                          W3
       every element is below v:          forall k :: 0 <= k < |r| ==> …                     W3
         (with Sorted(r), this is EmitRun's requires at v)
       the count of EVERY value x:                                                           R3
         forall x :: multiset(r)[x] == if 0 <= x < … then … else 0
         (c[x] for the values already done, 0 for all others, negative ones included: the
         condition bounds x on BOTH sides, which also keeps c[x] in range)
     At v = c.Length they give the three ensures.
  3. EmitRun (the milestone): r2 := r; then for t := 0 to n with body r2 := r2 + [v];.
     Three invariants, each an ensures with n replaced by t: the order, the bound <= v,
     and the multiplicity shape. Appending keeps the counts with no step.                    W2, R3
  Checkpoints. Without the "below v" invariant: "a precondition for this call could not be
  proved", at the EmitRun call. Without Sorted(r): the same precondition error, and "a
  postcondition could not be proved on this return path" on ensures Sorted(r). Without the
  multiplicity invariant: that postcondition error twice, on the ensures with multiset(r)[v]
  == c[v] and on the one with multiset(r)[x] > 0. With the condition x < v (no 0 <=): "index
  out of range" at c[x], and "this loop invariant could not be proved on entry". In EmitRun,
  without the bound invariant: the postcondition error on its first ensures, and "this
  invariant could not be proved to be maintained by the loop" on Sorted(r2).
*/

// BEGIN SPEC
predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }

method Emit(c: array<nat>) returns (r: seq<int>)
  ensures Sorted(r)
  ensures forall v :: 0 <= v < c.Length ==> multiset(r)[v] == c[v]
  ensures forall x :: multiset(r)[x] > 0 ==> 0 <= x < c.Length
// END SPEC
{
  r := [];
  for v := 0 to c.Length
    invariant Sorted(r)
    invariant forall k :: 0 <= k < |r| ==> r[k] < v   // WHY: with Sorted(r), EmitRun's requires
    invariant forall x :: multiset(r)[x] == if 0 <= x < v then c[x] else 0
  {
    r := EmitRun(r, v, c[v]);
  }
}

// MILESTONE (optional: change or delete)
// Append n copies of v to r. r is sorted and v is at least every element of r, so the result
// is sorted too; each count is r's, plus n for v.
method EmitRun(r: seq<int>, v: int, n: nat) returns (r2: seq<int>)
  requires Sorted(r) && forall k :: 0 <= k < |r| ==> r[k] <= v
  ensures Sorted(r2) && forall k :: 0 <= k < |r2| ==> r2[k] <= v
  ensures forall x :: multiset(r2)[x] == multiset(r)[x] + (if x == v then n else 0)
{
  r2 := r;
  for t := 0 to n
    invariant Sorted(r2)
    invariant forall k :: 0 <= k < |r2| ==> r2[k] <= v  // WHY: keeps Sorted(r2) when v is appended
    invariant forall x :: multiset(r2)[x] == multiset(r)[x] + (if x == v then t else 0)
  {
    r2 := r2 + [v];
  }
}

/* SKELETON · CountingSort
  1. var c := CountPhase(a, K);. Its ensures is about Count, the sort's ensures about
     multiset: the milestone CountIsMultiplicity (after CountingSort's body, before
     CopyToArray) says they agree. Prove it as R4 mirrored: Count peels the LAST element, so
     if |s| > 0, call it on s[..|s| - 1] (the induction hypothesis) and
     assert s == s[..|s| - 1] + [s[|s| - 1]]; (the split).                                  R4
  2. A forall statement calls the milestone on a[..] at every v in [0, K):
     forall v | 0 <= v < K { … }. Afterwards c[v] == multiset(a[..])[v] is known there.       R5
  3. var r := Emit(c);. Now every count agrees: for v in [0, K) both are c[v]; outside, Emit's
     last ensures gives 0 for r, and a has no such key.
  4. The multiset ensures then follows by itself (a multiset equation is checked value by
     value), but the length ensures does not: equal counts do not give |r| == a.Length.
     assert multiset(r) == multiset(a[..]);. One side is an array slice, so this one
     equation is enough here (R6_array).                                                     R6
  5. b := CopyToArray(r); (the milestone after CountIsMultiplicity). Its body is one
     initializer lambda reading r, which needs requires 0 <= i < |r| before the =>.
     b[..] == r is then known with no step.                                                  R1
  Checkpoints. Without the step-2 forall statement: "assertion might not hold", at the step-4
  assert. Without the step-4 assert: "a postcondition could not be proved on this return path",
  on ensures fresh(b) && b.Length == a.Length. In CountIsMultiplicity, without the split: the
  same postcondition error, on its ensures. Without the recursive call it still verifies: here
  Dafny's automatic induction supplies the hypothesis (the guide's R4 lemma turns that off).
  In CopyToArray, the lambda without its requires: "index out of range", at r[i] in the lambda.
*/

// BEGIN SPEC
method CountingSort(a: array<int>, K: nat) returns (b: array<int>)
  requires forall i :: 0 <= i < a.Length ==> 0 <= a[i] < K
  ensures fresh(b) && b.Length == a.Length
  ensures Sorted(b[..]) && multiset(b[..]) == multiset(a[..])
// END SPEC
{
  var c := CountPhase(a, K);
  forall v | 0 <= v < K {           // WHY: turns c[v] == Count(a[..], v) into multiset form (R5)
    CountIsMultiplicity(a[..], v);
  }
  var r := Emit(c);
  assert multiset(r) == multiset(a[..]);   // WHY: equal counts alone do not give |r| == a.Length (R6)
  b := CopyToArray(r);
}

// MILESTONE (optional: change or delete)
// Count and multiset agree: Count(s, v) is the multiplicity of v in s.
lemma CountIsMultiplicity(s: seq<int>, v: int)
  ensures Count(s, v) == multiset(s)[v]
{
  if |s| > 0 {
    CountIsMultiplicity(s[..|s| - 1], v);      // WHY: the induction hypothesis (R4)
    assert s == s[..|s| - 1] + [s[|s| - 1]];   // WHY: multiset(s) = the prefix's + [last] (R4)
  }
}

// MILESTONE (optional: change or delete)
// A fresh array holding the elements of r, in order.
method CopyToArray(r: seq<int>) returns (b: array<int>)
  ensures fresh(b) && b[..] == r
{
  b := new int[|r|](i requires 0 <= i < |r| => r[i]);   // WHY: the requires makes r[i] in range (R1)
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Four small jobs. CountPhase is W1 run from the left: start every count at 0 (R1), add 1 to
    c[a[i]] per element. Emit is W3 with the order flipped: for each value v from 0 up, append
    c[v] copies of v (the milestone EmitRun is W2 flipped). CountIsMultiplicity is R4 with the
    last element peeled instead of the first. CountingSort calls CountPhase, the lemma at every
    v (R5) and Emit, then copies r into a fresh array (R1).
H2. The invariants that matter are about COUNTS. CountPhase: c[v] is Count of v in a[..i], and
    the body starts with M020's unfolding step. Emit: one multiplicity-shaped invariant fixes
    every count at once (R3), plus Sorted(r) and "every element is below v", which carry
    EmitRun's requires. CountingSort: the lengths come from the multiset equation (R6).
H3. CountPhase: c := new nat[K](v => 0);
      invariant forall v :: 0 <= v < K ==> c[v] == Count(a[..i], v)
      in the body first: assert a[..i + 1][..i] == a[..i];
      after the loop: assert a[..a.Length] == a[..];
    Emit:  invariant Sorted(r)
           invariant forall k :: 0 <= k < |r| ==> r[k] < v
           invariant forall x :: multiset(r)[x] == if 0 <= x < v then c[x] else 0
    EmitRun: invariant forall x :: multiset(r2)[x] == multiset(r)[x] + (if x == v then t else 0)
    CountIsMultiplicity: if |s| > 0 { CountIsMultiplicity(s[..|s| - 1], v);
                                      assert s == s[..|s| - 1] + [s[|s| - 1]]; }
    CountingSort: forall v | 0 <= v < K { CountIsMultiplicity(a[..], v); }
                  assert multiset(r) == multiset(a[..]);  b := CopyToArray(r);
    CopyToArray:  b := new int[|r|](i requires 0 <= i < |r| => r[i]);
*/
