// M022 | Matrix transpose | 15-20 min | array2, nested loops
// GOAL
//   Transpose into a new matrix, then transpose a square matrix in place.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The methods below have SKELETONs: the order in which those entries are used.

/* SKELETON · Transpose
  1. Allocate t with the transposed shape: m.Length1 rows, m.Length0 columns. It is fresh, so
     writing t never changes m.                                                               R2
  2. Two nested loops: for i := 0 to m.Length0 (rows of m), inside it for j := 0 to m.Length1
     (columns of m). m[i, j] and t[j, i] are then both in bounds.                             R1, R3
  3. Outer invariant: the rows of m before i are copied:
       forall p, q :: 0 <= p < i && 0 <= q < m.Length1 ==> t[q, p] == …                       R3
       (the second postcondition, with its i, j renamed p, q and the row bound m.Length0
        replaced by the loop's i)
  4. Inner invariants: the outer one restated (the inner loop writes t, so it forgets
     everything else about t), plus the partial row: forall q :: 0 <= q < j ==> …             R3
  5. In the body: copy one cell, t[j, i] := m[i, j].
  Checkpoints. Without the restated outer invariant in the inner loop: one error, "this invariant
  could not be proved to be maintained by the loop", on the outer invariant. Without the
  partial-row invariant: the same error, on the same line.
*/

// BEGIN SPEC
method Transpose(m: array2<int>) returns (t: array2<int>)
  ensures fresh(t) && t.Length0 == m.Length1 && t.Length1 == m.Length0
  ensures forall i, j :: 0 <= i < m.Length0 && 0 <= j < m.Length1 ==> t[j, i] == m[i, j]
// END SPEC
{
  t := new int[m.Length1, m.Length0];
  for i := 0 to m.Length0
    invariant forall p, q :: 0 <= p < i && 0 <= q < m.Length1 ==> t[q, p] == m[p, q]
  {
    for j := 0 to m.Length1
      invariant forall p, q :: 0 <= p < i && 0 <= q < m.Length1 ==> t[q, p] == m[p, q]
      invariant forall q :: 0 <= q < j ==> t[q, i] == m[i, q]
    {
      t[j, i] := m[i, j];
    }
  }
}

/* SKELETON · TransposeInPlace
  1. n := m.Length0 (the matrix is square). Nested loops: for i := 0 to n, inside it
     for j := i + 1 to n, so each pair of cells (i, j), (j, i) is swapped exactly once.        R3
  2. In the body: swap m[i, j] with m[j, i] in one simultaneous assignment.                    R4
  3. Outer invariant: one formula for EVERY cell (p, q) of the matrix, in the R5 shape:
       m[p, q] == (if <(p, q) is done> then old(m[q, p]) else old(m[p, q]))                    R5
     A cell is done when it lies in a row or a column that is already processed.
  4. Inner invariant: the same shape (it covers the whole matrix, so it restates the outer one),
     with "done" also covering the cells of row i and column i swapped so far.                R3, R5
  Checkpoints. Without the outer invariant: two errors, the postcondition ("could not be proved
  on this return path") and "this loop invariant could not be proved on entry" on the inner
  invariant. With the inner invariant's "done" the same as the outer one (no partial row and
  column): two errors, "this invariant could not be proved to be maintained by the loop", on both
  invariants.
*/

// BEGIN SPEC
method TransposeInPlace(m: array2<int>)
  requires m.Length0 == m.Length1
  modifies m
  ensures forall i, j :: 0 <= i < m.Length0 && 0 <= j < m.Length0 ==> m[i, j] == old(m[j, i])
// END SPEC
{
  var n := m.Length0;
  for i := 0 to n
    invariant forall p, q :: 0 <= p < n && 0 <= q < n ==>
      m[p, q] == (if p < i || q < i then old(m[q, p]) else old(m[p, q]))
  {
    for j := i + 1 to n
      invariant forall p, q :: 0 <= p < n && 0 <= q < n ==>
        m[p, q] == (if p < i || q < i || (p == i && i < q < j) || (q == i && i < p < j)
                    then old(m[q, p]) else old(m[p, q]))
    {
      m[i, j], m[j, i] := m[j, i], m[i, j];
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Transpose: allocate (R2) and copy cell by cell with two nested loops (R3). In place: swap (i, j)
    with (j, i) (R4), only for j > i.
H2. Transpose: the R3 pair of inner invariants (outer one restated + partial row). In place, describe
    every cell at once (R5, W2): a cell is "done" (holds old(m[q, p])) when it lies in an already
    processed row or column; otherwise it still holds its old value.
H3. outer invariant: forall p, q :: 0 <= p < n && 0 <= q < n ==>
      m[p, q] == (if p < i || q < i then old(m[q, p]) else old(m[p, q]))
    (inner: also count p == i && i < q < j and q == i && i < p < j as done)
*/
