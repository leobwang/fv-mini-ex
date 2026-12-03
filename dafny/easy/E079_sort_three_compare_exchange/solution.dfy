// E079 | Sort three by compare-exchange | 2-3 min | if, method contracts, compare-exchange, sorted + multiset
// GOAL
//   CompEx(a, i, j) puts the pair a[i], a[j] in order (a[i] <= a[j]) by swapping them only when
//   they are out of order; nothing else changes. Sort3 sorts a 3-element array a by calling
//   CompEx: Sorted(s) says s[p] <= s[q] for every pair of positions p < q, and
//   multiset(a[..]) == multiset(old(a[..])) says a holds the same elements as before.
//
// GUIDE
//   Entries R1–R4 and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method below has a SKELETON: the order in which those entries are used.

/* SKELETON · CompEx
  1. One `if` with no `else`: when the pair is out of order, swap it with a parallel assignment
     (E014). When it is in order, do nothing.                                                 R1
  2. Nothing else. Each ensures is checked on both paths: the swap path gives the second half
     of the "either … or …" ensures, the do-nothing path the first half. The frame and the
     multiset ensures follow from the one parallel assignment, as in E014.                    R1
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", on the first ensures a[i] <= a[j]. Swapping always (no `if`): the same error.
*/

// BEGIN SPEC
predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }

method CompEx(a: array<int>, i: int, j: int)
  requires 0 <= i < j < a.Length
  modifies a
  ensures a[i] <= a[j]
  ensures (a[i] == old(a[i]) && a[j] == old(a[j])) || (a[i] == old(a[j]) && a[j] == old(a[i]))
  ensures forall k :: 0 <= k < a.Length && k != i && k != j ==> a[k] == old(a[k])
  ensures multiset(a[..]) == multiset(old(a[..]))
// END SPEC
{
  if a[i] > a[j] {
    a[i], a[j] := a[j], a[i];
  }
}

/* SKELETON · Sort3
  1. Only calls to CompEx, no loop and no inline swaps. At each call its requires (i < j, both
     in range) is a goal; afterwards only its ensures are known, never its body.              R3
  2. Three calls, a "sorting network" for three. The first two carry the largest element to
     position 2: each call's "either … or …" ensures says the larger value moved right or was
     already there.                                                                           R2, W1
  3. The third call orders the two left positions. Position 2 is untouched (the frame), and
     a[1] <= a[2] survives: the new a[1] is one of the two old left values, both <= a[2].      R2
  4. Sorted(a[..]) asks for all three pairs. The neighbour facts a[0] <= a[1] and
     a[1] <= a[2] are enough; the pair (0, 2) follows by itself. The multiset ensures is
     chained through the calls' own multiset ensures.                                        R4, R3
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", on ensures Sorted(a[..]) (and the proposition inside Sorted). Only the first two
  calls: the same error. Indices in the wrong order, CompEx(a, 1, 0): "a precondition for this
  call could not be proved". The three compare-exchanges written inline as `if`s instead of
  calls: "Verification out of resource (Sort3)".
*/

// BEGIN SPEC
method Sort3(a: array<int>)
  requires a.Length == 3
  modifies a
  ensures Sorted(a[..])
  ensures multiset(a[..]) == multiset(old(a[..]))
// END SPEC
{
  CompEx(a, 0, 1);
  CompEx(a, 1, 2);
  CompEx(a, 0, 1);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. CompEx: what must happen when a[i] > a[j], and what when not (R1)? Sort3: CompEx's ensures
    are all Sort3 can use (R3); which pairs must be compared, and in what order?
H2. CompEx: one `if` around a swap (R1). Sort3: three calls; the first two push the largest
    value to the end (W1, mirrored), the third orders what is left (R2), and the neighbour
    facts give Sorted (R4).
H3. if a[i] > a[j] { a[i], a[j] := a[j], a[i]; }
    CompEx(a, 0, 1);  CompEx(a, 1, 2);  CompEx(a, 0, 1);
*/
