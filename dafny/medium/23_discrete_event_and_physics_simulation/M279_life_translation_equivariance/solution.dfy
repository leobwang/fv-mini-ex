// M279 | Torus Life commutes with translation | 15-20 min | nested sequence comprehensions, extensionality on a sequence of sequences, index lemma, lifting a lemma with forall statements, induction on generations, cellular automaton, translation symmetry
// GOAL
//   Conway's Game of Life: every cell of an h x w grid is alive (true) or dead (false), and all
//   cells change at once, by a rule on the number of live cells among the 8 neighbours: 3 give a
//   live cell, 2 keep the cell as it is, any other number gives a dead cell (Rule). The grid is a
//   torus: it has no border, row h is row 0 again and row -1 is row h - 1, and columns wrap the
//   same way (Wrap). With only 1 or 2 rows or columns one cell may be counted several times.
//   Life(g, h, w) is the grid one generation after g, Gen(g, h, w, t) the grid after t generations.
//   Shift(g, h, w, dr, dc) is g moved dr rows down and dc columns to the right; what leaves at one
//   edge comes back in at the opposite edge, so 0 <= dr < h and 0 <= dc < w cover every move.
//   Prove that Life has no preferred position (a simulator with this symmetry is called translation
//   equivariant): moving the grid and then running it gives the same grid as running it and then
//   moving. That is why a glider (a 5-cell pattern that travels) is the same glider wherever it
//   starts. Two lemmas:
//     Equivariant      for one generation.
//     EquivariantGen   for any number t of generations. {:induction false} turns off Dafny's
//                      automatic induction on it: the induction hypothesis is a call you write.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// g is a grid of h rows with w cells each.
ghost predicate Rect(g: seq<seq<bool>>, h: int, w: int)
{
  |g| == h && forall r :: 0 <= r < h ==> |g[r]| == w
}

// The torus: an index at most n outside 0 .. n - 1 comes back in on the other side.
function Wrap(i: int, n: int): int
  requires -n <= i < 2 * n
{
  if i < 0 then i + n else if i >= n then i - n else i
}

// 1 if the cell at (i, j) is alive, else 0. The indexes may be one step outside the grid.
ghost function At(g: seq<seq<bool>>, h: int, w: int, i: int, j: int): int
  requires h > 0 && w > 0 && Rect(g, h, w)
  requires -1 <= i <= h && -1 <= j <= w
{
  if g[Wrap(i, h)][Wrap(j, w)] then 1 else 0
}

// The number of live cells among the 8 neighbours of (i, j).
ghost function N8(g: seq<seq<bool>>, h: int, w: int, i: int, j: int): int
  requires h > 0 && w > 0 && Rect(g, h, w)
  requires 0 <= i < h && 0 <= j < w
{
  At(g, h, w, i - 1, j - 1) + At(g, h, w, i - 1, j) + At(g, h, w, i - 1, j + 1) +
  At(g, h, w, i, j - 1) + At(g, h, w, i, j + 1) +
  At(g, h, w, i + 1, j - 1) + At(g, h, w, i + 1, j) + At(g, h, w, i + 1, j + 1)
}

// The Life rule, B3/S23: born with 3 live neighbours, survives with 2 or 3.
function Rule(alive: bool, n: int): bool
{
  n == 3 || (alive && n == 2)
}

ghost function NextCell(g: seq<seq<bool>>, h: int, w: int, i: int, j: int): bool
  requires h > 0 && w > 0 && Rect(g, h, w)
  requires 0 <= i < h && 0 <= j < w
{
  Rule(g[i][j], N8(g, h, w, i, j))
}

// One generation of the whole grid.
ghost function Life(g: seq<seq<bool>>, h: int, w: int): seq<seq<bool>>
  requires h > 0 && w > 0 && Rect(g, h, w)
  ensures Rect(Life(g, h, w), h, w)
{
  seq(h, i requires 0 <= i < h => seq(w, j requires 0 <= j < w => NextCell(g, h, w, i, j)))
}

// t generations.
ghost function Gen(g: seq<seq<bool>>, h: int, w: int, t: nat): seq<seq<bool>>
  requires h > 0 && w > 0 && Rect(g, h, w)
  ensures Rect(Gen(g, h, w, t), h, w)
  decreases t
{
  if t == 0 then g else Life(Gen(g, h, w, t - 1), h, w)
}

// The grid moved dr rows down and dc columns to the right.
ghost function Shift(g: seq<seq<bool>>, h: int, w: int, dr: int, dc: int): seq<seq<bool>>
  requires Rect(g, h, w) && 0 <= dr < h && 0 <= dc < w
  ensures Rect(Shift(g, h, w, dr, dc), h, w)
{
  seq(h, i requires 0 <= i < h => seq(w, j requires 0 <= j < w =>
    g[Wrap(i - dr, h)][Wrap(j - dc, w)]))
}
// END SPEC

/* SKELETON · Equivariant
  Work from the innermost fact outwards. Each of steps 1–3 is a small lemma of your own, outside
  the spec regions (after Equivariant's body, say).
  1. About Wrap alone: take one step of -1, 0 or +1 from index i, wrap, then look up where a shift
     by d reads (d places back, wrapped). You reach the same index as by going back first and
     taking the step second. Its body stays empty: if-then-else over integers needs no help.     R1
  2. About one cell: the cell of the shifted grid next to (i, j), at offset (di, dj), is the cell
     of g next to the place that (i, j) reads, at the same offset. State it with At, for any
     offsets di and dj in -1 .. 1. Its body is step 1 twice, for the rows and the columns.       R1
  3. About the count: N8 of the shifted grid at (i, j) is N8 of g at the place that (i, j) reads.
     Its body is step 2 once per neighbour: eight calls.                                         R2
     Shorter: skip step 2 and call step 1 here, for offsets -1 and 1 of the row and the column:
     four calls.
  4. Equivariant's body. The two sides are sequences of rows. Show every row equal, and inside
     that show every cell of the row equal: a forall statement in a forall statement, each with
     its ensures. In the innermost body call step 3; Life, NextCell and Rule unfold by
     themselves.                                                                         R3, R4, W1
  Checkpoints. Each gives one error.
    "a postcondition could not be proved on this return path": at Equivariant, for the empty body
    (the stub) and for a single forall over i and j together, even with the call of step 3 in it;
    at the lemma of step 3, when one of its eight (or four) calls is missing; at the lemma of
    step 2, when its body is empty.
    "possible violation of postcondition of forall statement": step 4 without the call of step 3.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
// Moving first and running second is running first and moving second.
lemma Equivariant(g: seq<seq<bool>>, h: int, w: int, dr: int, dc: int)
  requires Rect(g, h, w) && 0 <= dr < h && 0 <= dc < w
  ensures Life(Shift(g, h, w, dr, dc), h, w) == Shift(Life(g, h, w), h, w, dr, dc)
// END SPEC
{
  var a, b := Life(Shift(g, h, w, dr, dc), h, w), Shift(Life(g, h, w), h, w, dr, dc);
  forall i | 0 <= i < h ensures a[i] == b[i] {
    forall j | 0 <= j < w ensures a[i][j] == b[i][j] {
      N8Shift(g, h, w, dr, dc, i, j);
    }
  }
}

lemma N8Shift(g: seq<seq<bool>>, h: int, w: int, dr: int, dc: int, i: int, j: int)
  requires Rect(g, h, w) && 0 <= dr < h && 0 <= dc < w && 0 <= i < h && 0 <= j < w
  ensures N8(Shift(g, h, w, dr, dc), h, w, i, j) == N8(g, h, w, Wrap(i - dr, h), Wrap(j - dc, w))
{
  AtShift(g, h, w, dr, dc, i, j, -1, -1);
  AtShift(g, h, w, dr, dc, i, j, -1, 0);
  AtShift(g, h, w, dr, dc, i, j, -1, 1);
  AtShift(g, h, w, dr, dc, i, j, 0, -1);
  AtShift(g, h, w, dr, dc, i, j, 0, 1);
  AtShift(g, h, w, dr, dc, i, j, 1, -1);
  AtShift(g, h, w, dr, dc, i, j, 1, 0);
  AtShift(g, h, w, dr, dc, i, j, 1, 1);
}

// The neighbour of (i, j) at offset (di, dj) in the shifted grid.
lemma AtShift(g: seq<seq<bool>>, h: int, w: int, dr: int, dc: int, i: int, j: int, di: int, dj: int)
  requires Rect(g, h, w) && 0 <= dr < h && 0 <= dc < w && 0 <= i < h && 0 <= j < w
  requires -1 <= di <= 1 && -1 <= dj <= 1
  ensures At(Shift(g, h, w, dr, dc), h, w, i + di, j + dj)
    == At(g, h, w, Wrap(i - dr, h) + di, Wrap(j - dc, w) + dj)
{
  WrapShift(i, dr, di, h);
  WrapShift(j, dc, dj, w);
}

// One step of e, then the read of a shift by d: the order does not matter.
lemma WrapShift(i: int, d: int, e: int, n: int)
  requires 0 <= i < n && 0 <= d < n && -1 <= e <= 1
  ensures Wrap(Wrap(i + e, n) - d, n) == Wrap(Wrap(i - d, n) + e, n)
{
}

/* SKELETON · EquivariantGen
  1. Induction on t, the number of generations. For t = 0 both sides unfold to the same grid.
     Under if t > 0, call the lemma itself for t - 1 generations.                                R5
  2. Gen(.., t) is Life of the grid after t - 1 generations. So the one-generation lemma is needed
     for that later grid, not for the start grid.                                            R5, W2
  Checkpoints. The empty body (the stub), either call missing, or Equivariant called on g instead
  of on the later grid: one error, "a postcondition could not be proved on this return path".
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
// The same for t generations.
lemma {:induction false} EquivariantGen(g: seq<seq<bool>>, h: int, w: int, dr: int, dc: int, t: nat)
  requires Rect(g, h, w) && 0 <= dr < h && 0 <= dc < w
  ensures Gen(Shift(g, h, w, dr, dc), h, w, t) == Shift(Gen(g, h, w, t), h, w, dr, dc)
// END SPEC
{
  if t > 0 {
    EquivariantGen(g, h, w, dr, dc, t - 1);
    Equivariant(Gen(g, h, w, t - 1), h, w, dr, dc);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Follow one read. Cell (i, j) of the shifted grid looks at its neighbour, which holds a cell of
    g; cell (i, j) of the shifted Life grid holds a new cell of g, which looked at its neighbour.
    Both read the same cell of g, through two different index computations (R1). The rest is
    carrying that up: cell, count, row, grid (R2, R3, R4, combined in W1).
H2. Three lemmas: Wrap (R1), At at an offset (di, dj) (R1), N8 (R2, one call per neighbour); or
    only Wrap and N8, with four calls of the Wrap lemma. Then
    forall i ensures (row i equal) { forall j ensures (cell i, j equal) { the N8 lemma } } (W1).
    For t generations: the lemma at t - 1, then Equivariant at Gen(g, h, w, t - 1) (R5, W2).
H3. ensures Wrap(Wrap(i + e, n) - d, n) == Wrap(Wrap(i - d, n) + e, n)        for -1 <= e <= 1
    ensures At(Shift(g, h, w, dr, dc), h, w, i + di, j + dj)
         == At(g, h, w, Wrap(i - dr, h) + di, Wrap(j - dc, w) + dj)
    ensures N8(Shift(g, h, w, dr, dc), h, w, i, j)
         == N8(g, h, w, Wrap(i - dr, h), Wrap(j - dc, w))
*/
