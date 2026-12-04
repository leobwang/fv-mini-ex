// E095 | DP table borders | 1-3 min | array2, aggregate forall statement, old, dynamic programming
// GOAL
//   T is the table of an edit-distance DP: T[i, j] will hold the fewest one-letter inserts,
//   deletes and substitutions that turn the first i letters of one word into the first j letters
//   of another. T has T.Length0 rows (index i) and T.Length1 columns (index j). Fill its borders,
//   the base cases: T[i, 0] = i in column 0 (delete i letters), T[0, j] = j in row 0 (insert j).
//   Every interior cell (i >= 1 and j >= 1) keeps its value. Write one aggregate forall statement
//   per border, with no loop. The spec cannot force that: a loop with invariants also verifies.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · InitBorders
  1. Column 0: one forall statement over every row, 0 <= i < T.Length0 (the row is the FIRST
     index, so its bound is T.Length0). Its body writes T[i, 0] := i.                         R1, R2
  2. Row 0: a second forall statement over every column, 0 <= j < T.Length1, writing
     T[0, j] := j. The corner T[0, 0] is written by both statements, with 0 both times.        R2, W1
  3. Nothing for the interior: neither statement writes a cell with i >= 1 and j >= 1, so the
     verifier knows each such cell still equals old(T[i, j]).                                 R3
  Checkpoints. Empty body: two errors, "a postcondition could not be proved on this return
  path", on the column-0 and the row-0 ensures. Step 1 alone: the same error, on the row-0
  ensures only. The range 0 <= i <= T.Length0 in step 1: "index 0 out of range" on T[i, 0]
  (index 0 means the first index, the row). The bound T.Length1 in step 1: that index error
  again, plus the postcondition error on the column-0 ensures. Both borders as for loops with
  no invariants: three postcondition errors, the interior ensures included.
*/

// BEGIN SPEC
method InitBorders(T: array2<nat>)
  requires T.Length0 >= 1 && T.Length1 >= 1
  modifies T
  ensures forall i :: 0 <= i < T.Length0 ==> T[i, 0] == i
  ensures forall j :: 0 <= j < T.Length1 ==> T[0, j] == j
  ensures forall i, j :: 1 <= i < T.Length0 && 1 <= j < T.Length1 ==> T[i, j] == old(T[i, j])
// END SPEC
{
  forall i | 0 <= i < T.Length0 { T[i, 0] := i; }
  forall j | 0 <= j < T.Length1 { T[0, j] := j; }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two borders, two forall statements (R2). For each, ask which index is fixed at 0 and which
    one runs, and up to which length (R1).
H2. Column 0 fixes the second index and lets the row i run below T.Length0; row 0 fixes the
    first index and lets j run below T.Length1. The interior needs no code: cells outside a
    forall statement's range keep their values (R3), as W1's row r values do outside column c.
H3. forall i | 0 <= i < T.Length0 { T[i, 0] := i; }  then the same shape for row 0 with j.
*/
