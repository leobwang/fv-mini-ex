// E025 | Max element value | 3 min | ghost var [R05]
// GOAL
//   Return the largest element of a non-empty array. Track *where* it is with a ghost index,
//   so the "exists" ensures gets an explicit witness.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · MaxElement
  1. Start with m := a[0] and a ghost index w := 0 that records where m sits in a. Scan with
     i from 1: while i < a.Length.                                                            R2
  2. Three invariants:
       the bound:                    1 <= i <= a.Length
       w is a witness for m:         w is a scanned index (0 <= w < i), and a[w] is m         R2
       m bounds the scanned part:    forall j :: 0 <= j < i ==> a[j] <= …
  3. In the body: when a[i] beats m, set m to a[i] and move w along with it. Then i := i + 1.  R2
  4. After the loop i == a.Length. The third invariant is then the first ensures, and the fact
     a[w] == m hands the verifier the witness for the exists ensures.                          R1
  Checkpoints. Without the witness invariant (or without w at all): one error, "a postcondition
  could not be proved on this return path", on the ensures with exists. Setting m but not w:
  "this invariant could not be proved to be maintained by the loop", on the witness invariant.
  Without the forall invariant: the postcondition error on the ensures with forall. Starting
  at i := 0: "this loop invariant could not be proved on entry", on 1 <= i <= a.Length.
*/

// BEGIN SPEC
method MaxElement(a: array<int>) returns (m: int)
  requires a.Length > 0
  ensures forall i :: 0 <= i < a.Length ==> a[i] <= m
  ensures exists i :: 0 <= i < a.Length && a[i] == m
// END SPEC
{
  m := a[0];
  ghost var w := 0;
  var i := 1;
  while i < a.Length
    invariant 1 <= i <= a.Length
    invariant 0 <= w < i && a[w] == m
    invariant forall j :: 0 <= j < i ==> a[j] <= m
  {
    if a[i] > m {
      m := a[i];
      w := i;
    }
    i := i + 1;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start with m = a[0] and scan from index 1. A ghost index w remembers where m came from (R2).
H2. Invariants: m bounds every a[j] with 0 <= j < i; the ghost w is such an index, holding m.
    The fact a[w] == m is the witness the exists ensures needs (R1), as x == Double(k) is in R2.
H3. invariant 0 <= w < i && a[w] == m      invariant forall j :: 0 <= j < i ==> a[j] <= m
*/
