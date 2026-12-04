/* Guide for E095 (DP table borders).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E095_dp_table_borders/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E095` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no borders, no edit distance).
Assumed: Dafny basics (methods, `requires`/`ensures`, arrays, `modifies`, `old`) and the aggregate
forall statement on a one-dimensional array (E034).
*/
module E095Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None besides the methods each entry declares. Each one changes a two-dimensional array
  // `M: array2<int>` in place: M has M.Length0 rows and M.Length1 columns, and M[r, c] is the
  // cell in row r, column c.

  // ==== Part R ===============================================================================

  // R1 · `M[r, c]` (one cell of an array2) changes the GOAL LIST: every read or write of M[r, c]
  // adds two bounds goals, 0 <= r < M.Length0 for the FIRST index (the row) and
  // 0 <= c < M.Length1 for the second (the column). The write `M[r, c] := v` changes the
  // CONTEXT: afterwards M[r, c] == v, and every other cell keeps its value.
  method R1_cell(M: array2<int>, r: nat, c: nat)
    requires r < M.Length0 && c < M.Length1
    modifies M
    ensures M[r, c] == 5
  {
    // ? assert 0 < M.Length0;
    // ? assert c < M.Length0;
    M[r, c] := 5;                     // ◀ R1
    // ? assert r + 1 < M.Length0 ==> M[r + 1, c] == old(M[r + 1, c]);
  }

  // R2 · a forall statement over one index, `forall i | 0 <= i < M.Length0 { M[i, c] := e; }`,
  // changes the CONTEXT: it writes every cell of column c at once (e may mention i), and
  // afterwards M[i, c] == e is known for every row i. No loop and no invariant, as in E034; the
  // range bounds the first index, so it uses M.Length0. Writing a row instead fixes the first
  // index and lets the second run up to M.Length1.
  method R2_column(M: array2<int>, c: nat)
    requires c < M.Length1
    modifies M
    ensures forall i :: 0 <= i < M.Length0 ==> M[i, c] == 2 * i
  {
    forall i | 0 <= i < M.Length0 { M[i, c] := 2 * i; }      // ◀ R2
    // ? assert M.Length0 > 3 ==> M[3, c] == 6;
  }

  // R3 · a forall statement over two indices, `forall i, j | R(i, j) { M[i, j] := e; }`, changes
  // the CONTEXT: it writes exactly the cells (i, j) with R(i, j), and every cell outside R keeps
  // its value, so `M[i, j] == old(M[i, j])` (old: the value when the method started) is known for
  // those cells with no extra step. The same holds for R2's one-index form: only the cells it
  // writes change. Here: zero the top-left k-by-k block.
  method R3_block(M: array2<int>, k: nat)
    requires k <= M.Length0 && k <= M.Length1
    modifies M
    ensures forall i, j :: 0 <= i < k && 0 <= j < k ==> M[i, j] == 0
    ensures forall i, j :: 0 <= i < M.Length0 && 0 <= j < M.Length1 && (i >= k || j >= k) ==>
              M[i, j] == old(M[i, j])
  {
    forall i, j | 0 <= i < k && 0 <= j < k { M[i, j] := 0; }    // ◀ R3
    // ? assert k < M.Length0 && 0 < M.Length1 ==> M[k, 0] == 0;
    // ? assert k < M.Length0 && 0 < M.Length1 ==> M[k, 0] == old(M[k, 0]);
  }

  // ==== Part W ===============================================================================

  // W1 · R2 twice: write row r with 0, then column c with 1. Two forall statements run one after
  // the other. The second changes only column c, so the row values the first wrote survive
  // everywhere else (R3); the cell (r, c) where they cross is written twice, and the later
  // statement's value is the one it keeps.
  method W1_cross(M: array2<int>, r: nat, c: nat)
    requires r < M.Length0 && c < M.Length1
    modifies M
    ensures forall j :: 0 <= j < M.Length1 && j != c ==> M[r, j] == 0
    ensures forall i :: 0 <= i < M.Length0 ==> M[i, c] == 1
    ensures forall i, j :: 0 <= i < M.Length0 && 0 <= j < M.Length1 && i != r && j != c ==>
              M[i, j] == old(M[i, j])
  {
    forall j | 0 <= j < M.Length1 { M[r, j] := 0; }           // ◀ W1
    forall i | 0 <= i < M.Length0 { M[i, c] := 1; }
    // ? assert M[r, c] == 0;
    // ? assert M[r, c] == 1;
  }
}
