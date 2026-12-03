// E014 | Swap | 1-3 min | multiset, parallel assignment
// GOAL
//   Swap two array elements, then use Swap to reverse a 3-element array.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Swap
  1. One statement writes both positions: a parallel assignment whose right-hand sides are the
     two old values, crossed over. Both are read before either is written.                   R1
  2. Nothing else. The frame (every other element unchanged) and the permutation fact
     multiset(a[..]) == multiset(old(a[..])) follow from that statement by themselves.       R2
     If i == j, both left-hand sides name one element and get the same value: Dafny accepts it.
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", on the first ensures. Two plain assignments one after the other (first a[i], then
  a[j]) instead: the same error on the same ensures, at its second half a[j] == old(a[i]).
*/

// BEGIN SPEC
method Swap(a: array<int>, i: int, j: int)
  requires 0 <= i < a.Length && 0 <= j < a.Length
  modifies a
  ensures a[i] == old(a[j]) && a[j] == old(a[i])
  ensures forall k :: 0 <= k < a.Length && k != i && k != j ==> a[k] == old(a[k])
  ensures multiset(a[..]) == multiset(old(a[..]))
// END SPEC
{
  a[i], a[j] := a[j], a[i];
}

/* SKELETON · Reverse3
  1. Reversing three elements: position 1 stays, positions 0 and 2 trade places. One call to
     Swap does that; Swap's requires (both indices in range) becomes the call's goal.        R3
  2. After the call the verifier knows Swap's ensures at your arguments: the two moved values,
     the frame (so a[1] is unchanged) and the multiset fact. Together they give both ensures
     of Reverse3; the multiset one comes from Swap's own multiset ensures.           R3, R2, W1
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", on the first ensures (a[..] == [...]). A call that swaps the wrong pair (0 and 1):
  the same error.
*/

// BEGIN SPEC
method Reverse3(a: array<int>)
  requires a.Length == 3
  modifies a
  ensures a[..] == [old(a[2]), old(a[1]), old(a[0])]
  ensures multiset(a[..]) == multiset(old(a[..]))
// END SPEC
{
  Swap(a, 0, 2);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Swap: each of the two writes needs the *other* old value, so neither may go first (R1).
    Reverse3: which positions move, and which method already moves two elements?
H2. Swap: one parallel assignment (R1); the frame and the multiset ensures need nothing more (R2).
    Reverse3: one call (R3). Swap's ensures, its multiset one included, give both of Reverse3's (W1).
H3. a[i], a[j] := a[j], a[i];      and      Swap(a, 0, 2);
*/
