// H009 | Insertion sort | 45-75 min | nested loops, sorted + permutation, milestones [R14]
// GOAL
//   Sort the array in place by insertion sort: the result is sorted AND a permutation of the
//   input. The milestones below suggest one decomposition; change or delete them freely.
//   The check does not see which sort you use: any correct in-place sort passes.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · InsertionSort
  The work is shared with the milestones below: InsertionSort calls InsertOne, whose inner loop
  uses SortedExcept. W1 is the outer loop's shape, W2 the inner invariant's idea.
  1. InsertionSort: one loop, for i := 0 to a.Length, whose body is the call InsertOne(a, i).
     The caller sees only InsertOne's contract: its requires is the loop's property at i, its
     ensures the same property at i + 1, plus the permutation fact.                         R1
  2. Two outer invariants, exactly the facts InsertOne needs and gives back:
       the part already scanned is sorted:   Sorted(a[..i])                                 W1
       a is a permutation of the input:      multiset(a[..]) == multiset(old(a[..]))        R2
     At i = a.Length they are the two postconditions.
  3. InsertOne: j starts at i. Move a[j] left while its left neighbour is bigger:
       guard  j > 0 && a[j - 1] > a[j]   (&& short-circuits, so a[j - 1] is safe)           R4
       body   swap a[j - 1] and a[j] in one simultaneous assignment, then j := j - 1        R3
  4. Inner invariants:
       the order of a[..i + 1] (positions 0 to i inclusive) with one hole, at the moving
       position j:
         SortedExcept(a[..], i, j)   (pairs away from j are ordered, a[j] is <= everything
         to its right up to i; it holds at j = i because a[..i] is sorted)                  W2
       the permutation fact, as in step 2; the swap keeps it by itself                      R2
     No bound invariant on j is needed: SortedExcept's requires (0 <= j <= hi < |s|) is
     checked wherever the invariant is checked, then assumed, so 0 <= j <= i is known in
     the body and after the loop.                                                           R4
  5. After the inner loop the negated guard is known: j == 0 || a[j - 1] <= a[j].           R4
     With SortedExcept it gives Sorted(a[..i + 1]). The milestone ExceptToSorted states this
     step; Dafny 4.11 finds it alone (its empty body verifies, and InsertOne verifies without
     the call).
  Checkpoints (each measured on the solution). Without the InsertOne call:
  "this invariant could not be proved to be maintained by the loop" on Sorted(a[..i]). Without
  the invariant Sorted(a[..i]): "a postcondition could not be proved" (ensures Sorted(a[..])) and
  "a precondition for this call could not be proved" on InsertOne(a, i). Without either multiset
  invariant: "a postcondition could not be proved" on that method's multiset ensures. Without the
  swap: "this invariant could not be proved to be maintained by the loop", twice, on SortedExcept.
  Without the SortedExcept invariant: "a precondition for this call could not be proved", twice, on
  the ExceptToSorted call (with no such call: the postcondition ensures Sorted(a[..i + 1])). With
  the guard in the other order, a[j - 1] > a[j] && j > 0: "index out of range" four times on the
  while line (twice at a[j - 1], twice at a[j]), and "function precondition could not be proved"
  on the SortedExcept invariant (its requires 0 <= j).
*/

// BEGIN SPEC
predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }

method InsertionSort(a: array<int>)
  modifies a
  ensures Sorted(a[..])
  ensures multiset(a[..]) == multiset(old(a[..]))
// END SPEC
{
  for i := 0 to a.Length
    invariant Sorted(a[..i])
    invariant multiset(a[..]) == multiset(old(a[..]))
  {
    InsertOne(a, i);
  }
}

// MILESTONE (optional: change or delete; ExceptToSorted uses SortedExcept)
// "Sorted on positions 0 to hi inclusive, except that position j may be out of place, and s[j]
// is <= everything to its right up to hi."
ghost predicate SortedExcept(s: seq<int>, hi: int, j: int)
  requires 0 <= j <= hi < |s|
{
  (forall p, q :: 0 <= p < q <= hi && p != j && q != j ==> s[p] <= s[q]) &&
  (forall q :: j < q <= hi ==> s[j] <= s[q])
}

// MILESTONE (optional: change or delete)
lemma ExceptToSorted(s: seq<int>, hi: int, j: int)
  requires 0 <= j <= hi < |s| && SortedExcept(s, hi, j)
  requires j == 0 || s[j - 1] <= s[j]
  ensures Sorted(s[..hi + 1])
{
  // Dafny 4.11 proves this alone; the argument on paper is in HINTS H3.
}

// MILESTONE (optional: change or delete)
// Insert a[i] into the sorted prefix a[..i].
method InsertOne(a: array<int>, i: int)
  requires 0 <= i < a.Length && Sorted(a[..i])
  modifies a
  ensures Sorted(a[..i + 1])
  ensures multiset(a[..]) == multiset(old(a[..]))
{
  var j := i;
  while j > 0 && a[j - 1] > a[j]
    invariant SortedExcept(a[..], i, j)
    invariant multiset(a[..]) == multiset(old(a[..]))
  {
    a[j - 1], a[j] := a[j], a[j - 1];
    j := j - 1;
  }
  ExceptToSorted(a[..], i, j);  // not needed in Dafny 4.11; marks where the milestone is used
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. InsertionSort has W1's shape: a for loop whose body is one call, InsertOne(a, i), and whose
    invariants are what that call needs and gives back (R1). InsertOne moves a[i] left by swapping
    it with its left neighbour while that neighbour is bigger (R3, R4).
H2. Outer invariants: Sorted(a[..i]) and the permutation fact (R2). Inner invariant: the milestone
    SortedExcept(a[..], i, j), "sorted except at the moving position j" (W2's idea), plus the
    permutation fact, which swaps keep by themselves (R2). When the inner loop stops, the negated
    guard (R4) and SortedExcept give Sorted(a[..i + 1]).
H3. outer:  invariant Sorted(a[..i])
            invariant multiset(a[..]) == multiset(old(a[..]))
    inner:  while j > 0 && a[j - 1] > a[j]
              invariant SortedExcept(a[..], i, j)
              invariant multiset(a[..]) == multiset(old(a[..]))
    ExceptToSorted needs no steps in Dafny 4.11. On paper: a pair p < q that avoids j is
    SortedExcept's first half, a pair with p == j its second half; the pairs that need an
    argument are q == j: s[p] <= s[j - 1] (first half, or p == j - 1) <= s[j] (negated guard).
*/
