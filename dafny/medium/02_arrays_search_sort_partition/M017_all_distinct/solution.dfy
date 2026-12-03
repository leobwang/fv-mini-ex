// M017 | All distinct | 10-15 min | nested loops, pair invariants
// GOAL
//   Decide whether all elements are pairwise distinct, using two nested loops
//   (O(n^2), n = a.Length).
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · AllDistinct
  1. Two nested loops: the outer index i over the whole array, the inner index j over the
     indices after i only (each pair once, smaller index first).                              R2
  2. Inner body: at the first pair with a[i] == a[j], return false. The return leaves both
     loops; the rest of the body then knows a[i] != a[j].                                     R1
  3. Outer invariant, a pair invariant "every row p < i is done": every pair whose SMALLER
     index is below i holds different values.
       forall p, q :: 0 <= p < i && … ==> a[p] != a[q]                                       R3
  4. Inner invariant, the inner loop's own fact: a[i] differs from every a[q] already scanned
     in row i (i < q < j). The inner loop assigns only j, so the outer invariant survives it
     and need not be repeated (repeating it is harmless).                                     R2
  5. After both loops no pair was equal: return true. The outer invariant at i = a.Length is
     the postcondition.                                                                       R3
  Checkpoints. Without the inner invariant: one error, "this invariant could not be proved to
  be maintained by the loop", on the outer invariant. Without the outer invariant: "a
  postcondition could not be proved on this return path" at `return true;`. Without the early
  return: "this invariant could not be proved to be maintained by the loop" on the inner
  invariant. Starting the inner loop at j := i: the postcondition error at `return false;`.
*/

// BEGIN SPEC
method AllDistinct(a: array<int>) returns (b: bool)
  ensures b <==> forall i, j :: 0 <= i < j < a.Length ==> a[i] != a[j]
// END SPEC
{
  for i := 0 to a.Length
    invariant forall p, q :: 0 <= p < i && p < q < a.Length ==> a[p] != a[q]
  {
    for j := i + 1 to a.Length
      invariant forall q :: i < q < j ==> a[i] != a[q]
    {
      if a[i] == a[j] { return false; }
    }
  }
  return true;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Outer index i, inner index j from i + 1; return false on the first equal pair (R1). It is
    W1 with one array, and with each row starting just after its own index.
H2. Outer invariant: a pair invariant, every pair whose smaller index is < i is distinct (R3).
    Inner invariant: a[i] differs from every a[q] with i < q < j (R2). Finishing row i is what
    keeps the outer one.
H3. invariant forall p, q :: 0 <= p < i && p < q < a.Length ==> a[p] != a[q]
    inner: invariant forall q :: i < q < j ==> a[i] != a[q]
*/
