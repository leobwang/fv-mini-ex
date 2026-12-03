// E053 | Multiset multiplicity | 1-2 min | multiset, multiplicity m[x], multiset update m[x := n]
// GOAL
//   A multiset m counts copies: its multiplicity m[x] is how many copies of x it holds (0 when
//   x is absent). Write the body of AddCopies(m, x, k): m with k more copies of x, so x's
//   multiplicity grows by k and every other element y keeps its multiplicity. One expression.
//
// GUIDE
//   Entry R1: the one construct, an experiment (toggle its step, see the error it fixes); W1 uses it.
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · AddCopies
  1. The result is m with ONE multiplicity changed, x's: a multiplicity update m[x := n],
     where n is x's new number of copies. Every other multiplicity stays as in m.              R1
  2. The new count n is the old count of x in m plus k. The right-hand side reads the OLD
     multiset m, as in W1.                                                                     R1, W1
  Checkpoints. No update, body m (the stub): one error, "a postcondition could not be proved on
  this return path", on ensures AddCopies(m, x, k)[x] == m[x] + k. The update without the old
  count, m[x := k]: the same error on the same ensures. The second ensures holds in both cases.
*/

// BEGIN SPEC
function AddCopies(m: multiset<int>, x: int, k: nat): multiset<int>
  ensures AddCopies(m, x, k)[x] == m[x] + k
  ensures forall y :: y != x ==> AddCopies(m, x, k)[y] == m[y]
// END SPEC
{
  m[x := m[x] + k]
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Only the number of copies of x changes. Dafny can set one multiplicity directly (R1).
H2. m[x := n] is m with x's multiplicity set to n; all other multiplicities are kept (R1). Here n
    is "how many copies of x m already has" plus k, read from the old m (W1).
H3. m[x := m[x] + …]
*/
