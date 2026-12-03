// E009 | Adjacent equal pair | 2-3 min | exists, negated invariant
// GOAL
//   Return whether some element equals its right neighbour.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · HasAdjacentEqual
  1. An empty array has no pair: return false at once. This also lets the range invariant
     hold on entry.                                                                       R4
  2. A counter i from 0 and one loop whose guard says the pair (i, i + 1) is inside the
     array: while i + 1 < a.Length.                                                       R4
  3. Two invariants:
       i in range, bounded from both sides:            0 <= i < …                         R4
       no equal pair among those already scanned:      forall j :: 0 <= j < i ==> …       R2
         (the negated exists of the postcondition, as a forall, with i as the bound)
  4. In the body: if a[i] equals its right neighbour, return true; the current i is the
     witness of the exists. Otherwise step i.                                             R1, R3
  5. After the loop the second invariant covers every pair, which is "there is none":
     return false.                                                                        R2
  Checkpoints. Without step 1: one error, "this loop invariant could not be proved on
  entry", on the range invariant. Without the range invariant: two "index out of range"
  errors, at a[j] and at a[j + 1] in the other invariant; with the weaker 0 <= i <= a.Length
  instead, one, at a[j + 1]. Without the no-pair invariant: "a postcondition could not be
  proved on this return path" at return false. Without the return true: "this invariant
  could not be proved to be maintained by the loop" on the no-pair invariant.
*/

// BEGIN SPEC
method HasAdjacentEqual(a: array<int>) returns (b: bool)
  ensures b <==> exists i :: 0 <= i < a.Length - 1 && a[i] == a[i + 1]
// END SPEC
{
  if a.Length == 0 { return false; }
  var i := 0;
  while i + 1 < a.Length
    invariant 0 <= i < a.Length
    invariant forall j :: 0 <= j < i ==> a[j] != a[j + 1]
  {
    if a[i] == a[i + 1] { return true; }
    i := i + 1;
  }
  return false;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Returning true is easy to justify: the current i is the witness (R1, R3). What must hold to
    return false?
H2. Invariant: no pair seen so far is equal. Write it as a forall, not as a negated exists (R2).
    Every a[j + 1] in it must be in range: bound i from both sides (R4), after handling the
    empty array.
H3. (after returning false on an empty array) invariant 0 <= i < a.Length
    invariant forall j :: 0 <= j < i ==> a[j] != a[j + 1]
*/
