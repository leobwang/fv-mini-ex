// E057 | Multiplication table | 1-2 min | array2, two-argument initializer, Length0/Length1
// GOAL
//   Return a fresh two-dimensional array t with m rows (t.Length0 == m) and n columns
//   (t.Length1 == n) whose entry in row i, column j is t[i, j] == i * j, allocated and filled in
//   one statement.
//
// GUIDE
//   Entry R1 (the construct) and W1 (a combination): each an experiment (toggle its step, see
//   the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Table
  1. Allocate t with m rows and n columns, rows first: new int[m, n]( … ).                  R1
  2. Give the allocation a two-argument initializer, a lambda from (row, column) to the
     entry. The verifier then knows every entry, so both ensures hold with no loop.          R1
     The entry i * j is defined for every i and j, so this lambda needs no `requires`
     (W1 shows one that does).                                                               W1
  Checkpoints. Only `t := new int[m, n];`: one error, "a postcondition could not be proved on
  this return path", on the ensures about t[i, j]. Rows and columns swapped, new int[n, m]( … ):
  the same error on t.Length0 == m. The empty body: "out-parameter 't' … might be uninitialized
  at this return point", plus that postcondition error on fresh(t).
*/

// BEGIN SPEC
method Table(m: nat, n: nat) returns (t: array2<int>)
  ensures fresh(t) && t.Length0 == m && t.Length1 == n
  ensures forall i, j :: 0 <= i < m && 0 <= j < n ==> t[i, j] == i * j
// END SPEC
{
  t := new int[m, n]((i, j) => i * j);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Dafny can allocate a two-dimensional array and fill it in the same statement, as E033 did
    for one dimension (R1).
H2. new int[rows, cols](f), where f is a lambda of two arguments, (row, column) => entry. The
    first size is Length0 and the first index (R1).
H3. t := new int[m, n]((i, j) => …);
*/
