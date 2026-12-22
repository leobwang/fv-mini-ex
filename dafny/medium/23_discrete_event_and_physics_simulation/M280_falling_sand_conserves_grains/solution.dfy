// M280 | A falling-sand gravity tick conserves grains | 12-18 min | prefix induction, correction term, sequence comprehension, slice extensionality, lifting to a sum over columns, cellular automaton, falling sand
// GOAL
//   A falling-sand game keeps a grid of cells, each empty or holding one grain, and moves the
//   grains in discrete ticks. Here a column is a seq<bool>: true is a grain, index 0 is the cell
//   on the floor, the last index the cell under the ceiling. Fall(c) is column c after one
//   gravity tick. All cells change at the same time, and each new cell is read off the OLD column
//   (NewCell): a grain stays if it is on the floor or if the cell below it was full; an empty cell
//   fills if the cell above it had a grain. So a grain above an empty cell moves down by one. The
//   floor and the ceiling are dead: nothing leaves through the floor, nothing enters from above
//   the ceiling. Count(s) is the number of grains in s, counted from the last cell down (B turns
//   a bool into 0 or 1). A grid is a seq of columns, FallGrid applies Fall to every column, and
//   Total adds up the columns' counts. Grains never change column: the diagonal sliding of real
//   falling-sand games is not modeled.
//   Prove ColumnConserves: a tick keeps the number of grains in a column. Then prove
//   GridConserves: it keeps the number of grains in the grid. {:induction false} turns off
//   Dafny's automatic induction on both lemmas: each induction hypothesis is a call you write.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas below each have a SKELETON: the order in which those entries are used.

/* SKELETON · ColumnConserves
  1. Write a lemma of your own, outside the spec regions, about the lowest k cells: for every
     k <= |c| it compares Count(Fall(c)[..k]) with Count(c[..k]). The column c stays the same;
     only k gets smaller. (Cutting first and falling afterwards is something else: in c[..k] the
     cell above the cut is gone.)                                                          R1, R3
  2. The two counts are not always equal. Draw a few short columns with a cut at k and find when
     they differ, and by how much. Put that difference into the ensures as a correction term: an
     if-then-else over k and the cells next to the cut. It must be 0 at k = 0 and at k = |c|, and
     it may only read cells that exist.                                                    R4, W1
  3. Its body: induction on k. Under if k > 0, call the lemma at k - 1. Then one slice-of-a-slice
     step for c and one for Fall(c), so that both counts unfold by one cell. The case split on
     the cells around the cut needs nothing from you.                                  R2, R3, W1
  4. ColumnConserves's body: call your lemma at k = |c|, then say that the prefix of length |c|
     is the whole sequence, once for c and once for Fall(c).                               R3, W1
  Checkpoints. Each gives one error, "a postcondition could not be proved on this return path".
  At ColumnConserves's ensures: the empty body (the stub), or either assert of step 4 missing.
  At your lemma's ensures: no correction term, the recursive call missing, or either assert of
  step 3 missing. A correction term that reads c[k] without k < |c| gives three errors: "index
  out of range" at the c[k], and the postcondition error at both ensures.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
function B(b: bool): nat { if b then 1 else 0 }

// The number of grains in s.
function Count(s: seq<bool>): nat
{
  if s == [] then 0 else Count(s[..|s| - 1]) + B(s[|s| - 1])
}

// Cell i after one tick; every cell on the right-hand side is a cell of the old column.
function NewCell(c: seq<bool>, i: nat): bool
  requires i < |c|
{
  if c[i] then i == 0 || c[i - 1]        // a grain stays on the floor or on a full cell
  else i + 1 < |c| && c[i + 1]           // an empty cell fills from the cell above
}

// The column after one tick.
function Fall(c: seq<bool>): seq<bool>
{
  seq(|c|, i requires 0 <= i < |c| => NewCell(c, i))
}

lemma {:induction false} ColumnConserves(c: seq<bool>)
  ensures Count(Fall(c)) == Count(c)
// END SPEC
{
  Prefix(c, |c|);
  assert c[..|c|] == c;
  assert Fall(c)[..|c|] == Fall(c);
}

// 1 if a grain falls from cell k to cell k - 1: only after the tick is it among the lowest k cells.
function Crossing(c: seq<bool>, k: nat): nat
  requires k <= |c|
{
  if 0 < k < |c| && !c[k - 1] && c[k] then 1 else 0
}

lemma Prefix(c: seq<bool>, k: nat)
  requires k <= |c|
  ensures Count(Fall(c)[..k]) == Count(c[..k]) + Crossing(c, k)
{
  if k > 0 {
    Prefix(c, k - 1);
    assert c[..k][..k - 1] == c[..k - 1];
    // WHY: not Fall(c[..k - 1]): cutting first removes the cell above the cut.
    assert Fall(c)[..k][..k - 1] == Fall(c)[..k - 1];
  }
}

/* SKELETON · GridConserves
  1. Induction on the grid without its last column, because that is how Total unfolds. Under
     if g != [], name n, the number of the other columns, and call GridConserves on them.  R3, W2
  2. For the last column, call ColumnConserves.                                                W2
  3. Total(FallGrid(g)) unfolds to a sum over FallGrid(g)[..n], and step 1 speaks about FallGrid
     of the first n columns. Assert that the two grids are equal: a column falls by itself, so
     here, unlike inside a column, the cut makes no difference.                            R5, W2
  Checkpoints. The empty body (the stub), or any one of the three steps missing: one error, "a
  postcondition could not be proved on this return path".
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
// One tick of the whole grid: every column falls by itself.
function FallGrid(g: seq<seq<bool>>): seq<seq<bool>>
{
  seq(|g|, x requires 0 <= x < |g| => Fall(g[x]))
}

// The number of grains in the grid.
function Total(g: seq<seq<bool>>): nat
{
  if g == [] then 0 else Total(g[..|g| - 1]) + Count(g[|g| - 1])
}

lemma {:induction false} GridConserves(g: seq<seq<bool>>)
  ensures Total(FallGrid(g)) == Total(g)
// END SPEC
{
  if g != [] {
    var n := |g| - 1;
    GridConserves(g[..n]);
    ColumnConserves(g[n]);
    assert FallGrid(g)[..n] == FallGrid(g[..n]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compare the lowest k cells before and after the tick (R3). Grains move only between
    neighbouring cells, so only one move can change that count: the one across the cut. In which
    direction does it go, and which two cells decide whether it happens?
H2. A lemma over k <= |c|: the new count of the lowest k cells is the old count, plus 1 when a
    grain falls through the cut (R4; in W1 a book leaves the prefix, here a grain enters it).
    Prove it by induction on k with W1_prefix's three steps, then call it at k = |c| as in
    W1_pass. GridConserves has W2's three steps, with ColumnConserves as the fact for one column.
H3. The grain falls through the cut when cell k - 1 is empty and cell k has a grain:
      lemma Prefix(c: seq<bool>, k: nat)
        requires k <= |c|
        ensures Count(Fall(c)[..k])
          == Count(c[..k]) + (if 0 < k < |c| && !c[k - 1] && c[k] then 1 else 0)
    Its step for c: assert c[..k][..k - 1] == c[..k - 1];   and the same for Fall(c).
    The step in GridConserves: assert FallGrid(g)[..n] == FallGrid(g[..n]);
*/
