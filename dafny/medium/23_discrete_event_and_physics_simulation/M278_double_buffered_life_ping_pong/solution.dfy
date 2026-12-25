// M278 | Double-buffered Life on a torus with ping-pong buffers | 15-20 min | array2, nested loops, aliasing, ghost snapshot of an array, swapping references, ghost iteration, cellular automaton
// GOAL
//   Conway's Game of Life: every cell of an h x w grid is alive (true) or dead (false), and all
//   cells change at once, by a rule on the number of live cells among the 8 neighbours: 3 give a
//   live cell, 2 keep the cell as it is, any other number gives a dead cell (Rule). The grid is a
//   torus: it has no border, row h is row 0 again and row -1 is row h - 1, and columns wrap the
//   same way (Wrap). With only 1 or 2 rows or columns one cell may be counted several times.
//   Life(g, h, w) is the grid one generation after g, NextCell(g, h, w, i, j) its cell (i, j), and
//   Gen(g, h, w, t) the grid after t generations. Such a grid value is ghost, a sequence of rows;
//   Grid(a) is the snapshot of the array a: the grid value it holds now.
//   Updating one array in place is wrong: a cell would count neighbours that have changed already.
//   So simulators use double buffering: read one array, write another. Write two methods:
//     StepInto(src, dst): one generation from src into dst. Use two nested loops: one `forall`
//       assignment verifies too, but it skips the loop invariants, half of this exercise.
//     Run(a, b, T): T generations from the grid in a, with a and b as the only buffers. After each
//       one the buffers trade roles ("ping-pong"): swap the references, never copy the cells back.
//       Return the buffer that holds generation T (a if T = 0). Both arrays may be overwritten.
//   Ext (an array that agrees with g cell by cell has the snapshot g) is given, with its proof.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two methods below each have a SKELETON: the order in which those entries are used.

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

// The grid value that the array a holds now.
ghost function Grid(a: array2<bool>): seq<seq<bool>>
  reads a
  ensures Rect(Grid(a), a.Length0, a.Length1)
{
  seq(a.Length0, i requires 0 <= i < a.Length0 reads a =>
    seq(a.Length1, j requires 0 <= j < a.Length1 reads a => a[i, j]))
}

// Given: an array that agrees with g cell by cell has the snapshot g.
lemma Ext(a: array2<bool>, g: seq<seq<bool>>)
  requires Rect(g, a.Length0, a.Length1)
  requires forall i, j :: 0 <= i < a.Length0 && 0 <= j < a.Length1 ==> a[i, j] == g[i][j]
  ensures Grid(a) == g
{
  forall i | 0 <= i < a.Length0 ensures Grid(a)[i] == g[i] { }
}
// END SPEC

/* SKELETON · StepInto
  1. NextCell, N8, At and Grid are ghost, so code may not call them. Wrap and Rule are compiled.
     Write a small compiled function of your own, outside the spec regions (after the method,
     say): 1 or 0 for the cell of an array at (i, j), where both indexes may be one step outside.
     It is At, reading an array instead of a grid value. It needs At's bounds, a reads clause,
     and an ensures: its value is At of the array's snapshot at the same place.                 R1
  2. Two nested loops, over the rows i and the columns j of dst.                                R3
  3. Outer invariant: the finished rows are right. It is the ensures with the row bound
     replaced by i and its variables renamed.                                                   R3
  4. Inner invariants: the outer one restated, plus the finished part of row i.             R3, W1
  5. In the body: add up the 8 neighbours in src with your function, then write dst[i, j] with
     Rule. Read src only.                                                                   R1, W1
  6. Nothing to write for "src still holds the old grid": only dst is written and src != dst, so
     Grid(src) == old(Grid(src)) is known everywhere in the method.                             R2
  Checkpoints. The empty body (the stub), and both loops with no invariant at all: one error, "a
  postcondition could not be proved on this return path".
  Without the restated outer invariant in the inner loop, or without the finished part of row i:
  one error, "this invariant could not be proved to be maintained by the loop", on the outer
  invariant. Reading one neighbour from dst instead of src: the same error, on the finished part
  of row i. Without the ensures of step 1 the reference solution gives "Verification out of
  resource (StepInto)": the verifier must unfold the function at all 8 neighbours (a body written
  differently may still pass). If you see that message, check step 1 first.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method StepInto(src: array2<bool>, dst: array2<bool>)
  requires src != dst
  requires src.Length0 == dst.Length0 > 0 && src.Length1 == dst.Length1 > 0
  modifies dst
  ensures forall i, j :: 0 <= i < dst.Length0 && 0 <= j < dst.Length1 ==>
    dst[i, j] == NextCell(old(Grid(src)), src.Length0, src.Length1, i, j)
// END SPEC
{
  var h, w := src.Length0, src.Length1;
  for i := 0 to h
    invariant forall r, c :: 0 <= r < i && 0 <= c < w ==> dst[r, c] == NextCell(Grid(src), h, w, r, c)
  {
    for j := 0 to w
      invariant forall r, c :: 0 <= r < i && 0 <= c < w ==> dst[r, c] == NextCell(Grid(src), h, w, r, c)
      invariant forall c :: 0 <= c < j ==> dst[i, c] == NextCell(Grid(src), h, w, i, c)
    {
      var n := Bit(src, i - 1, j - 1) + Bit(src, i - 1, j) + Bit(src, i - 1, j + 1) +
               Bit(src, i, j - 1) + Bit(src, i, j + 1) +
               Bit(src, i + 1, j - 1) + Bit(src, i + 1, j) + Bit(src, i + 1, j + 1);
      dst[i, j] := Rule(src[i, j], n);
    }
  }
}

// The compiled twin of At: it reads the array instead of its ghost snapshot.
function Bit(a: array2<bool>, i: int, j: int): int
  requires a.Length0 > 0 && a.Length1 > 0
  requires -1 <= i <= a.Length0 && -1 <= j <= a.Length1
  reads a
  ensures Bit(a, i, j) == At(Grid(a), a.Length0, a.Length1, i, j)   // WHY: else out of resource
{
  if a[Wrap(i, a.Length0), Wrap(j, a.Length1)] then 1 else 0
}

/* SKELETON · Run
  1. cur starts as a, a second reference nxt as b. One loop over t := 0 to T. What cur refers to
     at the start of round t holds generation t; what nxt refers to is free to overwrite.       R5
  2. Two invariants:
       the references: cur and nxt are the two buffers a and b, in one order or the other;      R5
       the content: the snapshot of cur is generation t of the grid that a held when the
         method started (a itself is overwritten in round 1 of the loop, counting from 0).  R6, W2
  3. In the body, one generation: StepInto from cur into nxt.
  4. Its ensures speaks about single cells, Gen about whole grids. One call of the given Ext
     turns "every cell of nxt is a NextCell" into "the snapshot of nxt is Life of the snapshot
     of cur".                                                                                   R4
  5. Swap the two references in one assignment. No cell moves.                              R5, W2
  6. Nothing to write after the loop: the invariants at t = T are the two ensures.              R6
  Checkpoints. The empty body (the stub): three errors, "a postcondition could not be proved on
  this return path" for each ensures, then "out-parameter 'cur' … might be uninitialized at this
  return point".
  Without step 4, or without the swap: one error, "this invariant could not be proved
  to be maintained by the loop", on the content invariant. Without the references invariant: five
  errors, all at the StepInto call, the first "call might violate context's modifies clause", the
  others "a precondition for this call could not be proved". Without the content invariant: one
  error, "a postcondition could not be proved on this return path", on the second ensures.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method Run(a: array2<bool>, b: array2<bool>, T: nat) returns (cur: array2<bool>)
  requires a != b
  requires a.Length0 == b.Length0 > 0 && a.Length1 == b.Length1 > 0
  modifies a, b
  ensures cur == a || cur == b
  ensures Grid(cur) == Gen(old(Grid(a)), a.Length0, a.Length1, T)
// END SPEC
{
  var h, w := a.Length0, a.Length1;
  cur := a;
  var nxt := b;
  for t := 0 to T
    invariant {cur, nxt} == {a, b}
    invariant Grid(cur) == Gen(old(Grid(a)), h, w, t)   // WHY old: the loop overwrites a
  {
    StepInto(cur, nxt);
    Ext(nxt, Life(Grid(cur), h, w));
    cur, nxt := nxt, cur;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. StepInto is W1 with another rule: a compiled reader for one cell (R1), two nested loops, and the
    restated-plus-partial-row pair of invariants (R3). Run is W2 with grids for lists: two
    references that trade places (R5), and an invariant that says which generation cur holds (R6).
H2. StepInto: the ensures with r < i for the row bound is the outer invariant; the inner loop has
    it again, plus the cells c < j of row i. Write the reader with Wrap on both indexes, tie it
    to At with an ensures (R1), and add its 8 values. Run: one invariant about the set
    {cur, nxt}, one about Grid(cur) with old(Grid(a)) in it; between StepInto and the swap, call
    Ext at nxt and Life of cur's snapshot (R4).
H3. with h, w := src.Length0, src.Length1:
      invariant forall r, c :: 0 <= r < i && 0 <= c < w ==> dst[r, c] == NextCell(Grid(src), h, w, r, c)
      invariant forall c :: 0 <= c < j ==> dst[i, c] == NextCell(Grid(src), h, w, i, c)
      reader: if a[Wrap(i, a.Length0), Wrap(j, a.Length1)] then 1 else 0
              ensures Bit(a, i, j) == At(Grid(a), a.Length0, a.Length1, i, j)
    with h, w := a.Length0, a.Length1:
      invariant {cur, nxt} == {a, b}
      invariant Grid(cur) == Gen(old(Grid(a)), h, w, t)
      in the body, after StepInto(cur, nxt): Ext(nxt, Life(Grid(cur), h, w));
*/
