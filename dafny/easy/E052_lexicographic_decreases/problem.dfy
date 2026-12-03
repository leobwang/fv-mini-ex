// E052 | Lexicographic decreases | 1-2 min | decreases, lexicographic tuple, default decreases, termination
// GOAL
//   Moves(col, row) counts the steps of a two-digit counter (row = tens, col = ones) down to 0: a
//   step lowers col by 1, or, when col is 0, lowers row by 1 and resets col to 9. Body and ensures
//   are frozen. Write the one missing line in the gap between the spec regions: a termination
//   measure. (AllStarts uses Moves at every start, so a `requires` in the gap cannot help.)
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Moves
  1. Find the call that the default measure rejects. With no clause, Dafny measures the
     parameters in order, col first; at the reset call col goes from 0 up to 9.               R2
  2. In the gap, write `decreases` with a tuple whose FIRST component goes down at the reset
     call and stays the same at the other call, where the second component goes down.        R1
  Checkpoints. No clause (the stub): one error, "cannot prove termination; try supplying a
  decreases clause", at the call Moves(9, row - 1). The parameters in order written out,
  `decreases col, row`: "decreases clause might not decrease" at the same call.
*/

// BEGIN SPEC
function Moves(col: nat, row: nat): nat
  ensures Moves(col, row) == 10 * row + col
// END SPEC
  // the termination measure goes here
// BEGIN SPEC
{
  if col > 0 then 1 + Moves(col - 1, row)
  else if row > 0 then 1 + Moves(9, row - 1)
  else 0
}

lemma AllStarts(col: nat, row: nat)
  ensures Moves(col, row) == 10 * row + col
{
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The error points at Moves(9, row - 1). Which parameter goes down there, and which goes up (R2)?
H2. A lexicographic tuple puts the parameter that goes down at the reset call first; the other one
    only has to go down when the first stays the same (R1, as R1_Total's `decreases |s|, k`).
H3. decreases row, col
*/
