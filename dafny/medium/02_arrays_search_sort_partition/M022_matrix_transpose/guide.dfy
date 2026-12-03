/* Guide for M022 (Matrix transpose).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M022_matrix_transpose/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M022` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no transpose: reversals instead).
Assumed: Dafny basics (methods, `requires`/`ensures`, `modifies`, `old`, loops with invariants,
1-D arrays).
*/
module M022Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // At(m, i, j) = the element in row i, column j of m. It states its bounds as a `requires`, so a
  // call outside the matrix is reported as a precondition error at the call.
  function At(m: array2<int>, i: int, j: int): int
    reads m
    requires 0 <= i < m.Length0 && 0 <= j < m.Length1
  {
    m[i, j]
  }

  // ==== Part R ===============================================================================

  // R1 · `m: array2<int>` with `m.Length0`, `m.Length1` and `m[i, j]` changes the GOAL LIST: every
  // `m[i, j]` asks for 0 <= i < m.Length0 (rows, the FIRST index) and 0 <= j < m.Length1 (columns,
  // the SECOND index). Mixing them up is an error unless the matrix is square.
  method R1_corner(m: array2<int>) returns (x: int)
    requires m.Length0 > 0 && m.Length1 > 0     // ◀ R1
  {
    x := At(m, m.Length0 - 1, m.Length1 - 1);
    // ? x := At(m, m.Length1 - 1, m.Length0 - 1);
  }

  // R2 · `t := new int[r, c];` changes the CONTEXT: afterwards t.Length0 == r, t.Length1 == c, and
  // fresh(t), so t is different from every array that existed before. A method that returns it says
  // `ensures fresh(t)`; a caller then knows the result is not one of its own arrays.
  method R2_make(r: nat, c: nat) returns (t: array2<int>)
    ensures fresh(t)            // ◀ R2
    ensures t.Length0 == r && t.Length1 == c
  {
    t := new int[r, c];
    // ? assert t.Length0 == r && t.Length1 == c;
  }

  method R2_caller(a: array2<int>) returns (b: array2<int>)
    ensures b != a
  {
    b := R2_make(2, 3);
    // ? assert b.Length0 == 2;
  }

  // R3 · nested `for` loops change the GOAL LIST twice. The inner loop writes b, so inside it the
  // verifier forgets EVERYTHING about b's elements except the inner invariants. The inner loop
  // therefore needs two invariants: the outer one restated (rows already finished), and the
  // partial row (columns already written in row i). At the inner loop's end (j = b.Length1) the
  // partial row is the whole row i, which is what the outer invariant needs for i + 1.
  method R3_table(b: array2<int>)
    modifies b
    ensures forall p, q :: 0 <= p < b.Length0 && 0 <= q < b.Length1 ==> b[p, q] == p * q
  {
    for i := 0 to b.Length0
      invariant forall p, q :: 0 <= p < i && 0 <= q < b.Length1 ==> b[p, q] == p * q
    {
      for j := 0 to b.Length1
        invariant forall p, q :: 0 <= p < i && 0 <= q < b.Length1 ==> b[p, q] == p * q   // ◀ R3
        invariant forall q :: 0 <= q < j ==> b[i, q] == i * q                             // ◀ R3
      {
        b[i, j] := i * j;
      }
      // ? assert forall q :: 0 <= q < b.Length1 ==> b[i, q] == i * q;
    }
  }

  // R4 · swapping two cells, `m[i, j], m[k, l] := m[k, l], m[i, j];`, changes the CONTEXT: both
  // right-hand sides are read BEFORE either cell is written, so the two cells trade values, and
  // every other cell keeps its value. (If the two cells are the same, both sides are equal and
  // nothing changes.)
  method R4_swap(m: array2<int>, i: int, j: int, k: int, l: int)
    requires 0 <= i < m.Length0 && 0 <= j < m.Length1
    requires 0 <= k < m.Length0 && 0 <= l < m.Length1
    modifies m
    ensures m[i, j] == old(m[k, l]) && m[k, l] == old(m[i, j])
  {
    m[i, j], m[k, l] := m[k, l], m[i, j];   // ◀ R4
    // ? assert forall p, q :: 0 <= p < m.Length0 && 0 <= q < m.Length1 && !(p == i && q == j) && !(p == k && q == l) ==> m[p, q] == old(m[p, q]);
  }

  // Two separate writes are not a swap: the second one reads the cell the first one overwrote.
  method R4_sequential(m: array2<int>, i: int, j: int, k: int, l: int)
    requires 0 <= i < m.Length0 && 0 <= j < m.Length1
    requires 0 <= k < m.Length0 && 0 <= l < m.Length1
    modifies m
  {
    m[i, j] := m[k, l];
    m[k, l] := m[i, j];
    // ? assert m[k, l] == old(m[i, j]);
  }

  // R5 · an in-place loop's invariant describes EVERY element at once, with `old` and an
  // `if … then … else`: done elements hold their new value, the others still hold their old
  // value. It changes the GOAL LIST: the loop writes a, so the verifier keeps only what the
  // invariant says about a; the "else old(a[k])" part is how it still knows the untouched elements.
  method R5_double(a: array<int>)
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> a[k] == 2 * old(a[k])
  {
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < a.Length ==> a[k] == (if k < i then 2 * old(a[k]) else old(a[k]))   // ◀ R5
    {
      // ? assert a[i] == old(a[i]);
      a[i] := 2 * a[i];
    }
  }

  // With only the "done" part, the untouched elements are forgotten inside the loop.
  method R5_done_only(a: array<int>)
    modifies a
  {
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> a[k] == 0
    {
      // ? assert forall k :: i <= k < a.Length ==> a[k] == old(a[k]);
      a[i] := 0;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R5: reverse a 1-D array in place by swapping a[i] with a[n - 1 - i] for i < n / 2.
  //   invariant: an element is done when it lies in the first i or the last i positions; done
  //   elements hold old(a[n - 1 - k]), the others old(a[k]) (R5);
  //   in the body: one swap finishes two elements at once (R4).
  method W1_reverse(a: array<int>)
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> a[k] == old(a[a.Length - 1 - k])
  {
    var n := a.Length;
    for i := 0 to n / 2
      invariant forall k :: 0 <= k < n ==> a[k] == (if k < i || n - 1 - i < k then old(a[n - 1 - k]) else old(a[k]))   // ◀ W1
    {
      a[i], a[n - 1 - i] := a[n - 1 - i], a[i];   // ◀ W1
    }
  }

  // W2 · R3 + R4 + R5: reverse every row of a matrix in place. Both loops carry a whole-matrix
  // invariant in the R5 shape. The outer one: rows before i are done. The inner one: the same,
  // plus the cells of row i that the swaps so far have finished (both ends of the row).
  method W2_reverse_rows(m: array2<int>)
    modifies m
    ensures forall p, q :: 0 <= p < m.Length0 && 0 <= q < m.Length1 ==> m[p, q] == old(m[p, m.Length1 - 1 - q])
  {
    var r, c := m.Length0, m.Length1;
    for i := 0 to r
      invariant forall p, q :: 0 <= p < r && 0 <= q < c ==> m[p, q] == (if p < i then old(m[p, c - 1 - q]) else old(m[p, q]))   // ◀ W2
    {
      for j := 0 to c / 2
        invariant forall p, q :: 0 <= p < r && 0 <= q < c ==> m[p, q] == (if p < i || (p == i && (q < j || c - 1 - j < q)) then old(m[p, c - 1 - q]) else old(m[p, q]))   // ◀ W2
      {
        m[i, j], m[i, c - 1 - j] := m[i, c - 1 - j], m[i, j];
      }
    }
  }
}
