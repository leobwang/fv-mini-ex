// E008 | All positive | 2-3 min | array, Length, forall
// GOAL
//   Return whether every element of the array is positive.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · AllPositive
  1. An index i from 0 and one loop, while i < a.Length, with the bound invariant
     0 <= i <= a.Length (the a[j] in the step-2 invariant needs i <= a.Length).          R1, R2
  2. A second invariant: every element scanned so far is positive. Its shape:
       forall j :: 0 <= j < i ==> …                                                      R3
  3. In the body: if a[i] is not positive, return false (a[i] is the element that breaks
     the postcondition's forall). After that line the verifier knows a[i] > 0, which
     grows the prefix of step 2 by one element; then i := i + 1.                         R4, R3
  4. After the loop, i == a.Length, so the step-2 invariant covers the whole array:
     return true.                                                                        R2
  Checkpoints. Without the step-1 invariant: one error, "index out of range", on the a[j] inside
  the step-2 invariant. Without the step-2 invariant: "a postcondition could not be proved on this
  return path" at return true. Without the early return, or with b := false and no return, or
  with the test a[i] < 0: "this invariant could not be proved to be maintained by the loop" on
  the step-2 invariant.
*/

// BEGIN SPEC
method AllPositive(a: array<int>) returns (b: bool)
  ensures b <==> forall i :: 0 <= i < a.Length ==> a[i] > 0
// END SPEC
{
  var i := 0;
  while i < a.Length
    invariant 0 <= i <= a.Length
    invariant forall j :: 0 <= j < i ==> a[j] > 0
  {
    if a[i] <= 0 { return false; }
    i := i + 1;
  }
  return true;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Scan left to right with a while loop (R2); return false at the first element that is not
    positive (R4).
H2. Two invariants: the bound on i (R2) and "the prefix a[0..i) is all positive" (R3). After the
    early return the verifier knows a[i] > 0, so the prefix grows by one; at exit i == a.Length
    and the prefix is the whole array. W1 has the same shape with "different from key".
H3. invariant 0 <= i <= a.Length   invariant forall j :: 0 <= j < i ==> a[j] > 0
*/
