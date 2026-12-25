// H158 | In-place Life with two line buffers equals the double-buffered step | 60-90 min | array2, in-place update, line buffers, two-version invariant, invariant design, ghost parameter, named predicates, loop modifies clause, opaque and reveal, swapping references, frame reasoning, milestones, cellular automaton
// GOAL
//   Conway's Game of Life: every cell of a grid is alive (true) or dead (false). All cells change
//   at once, by a rule on the number of live cells among the 8 neighbours: 3 give a live cell, 2
//   keep the cell as it is, any other number gives a dead cell (Rule). Here the border is dead:
//   every cell outside the grid counts as dead, for ever. A grid value g (type Cells) is a
//   sequence of rows. At(g, i, j) is 1 if the cell in row i, column j of g is alive and 0 if it
//   is dead or outside g, N8(g, i, j) the number of live neighbours of (i, j), and
//   NextCell(g, i, j) the cell (i, j) one step later. Grid(a) is the ghost snapshot of the array
//   a: the grid value it holds now. Ghost means: for specs, invariants and asserts, not for code.
//   The simple way to make a step reads the old grid from one array and writes the new one into a
//   second array of the same size (double buffering). A small device has no room for a second
//   grid. Write StepInPlace(a, up, mid), which makes one step IN PLACE: it overwrites a, and its
//   only other storage is two LINE BUFFERS, up and mid, arrays as long as one row. (Image filters
//   on small devices work in the same way.) A cell overwritten too early is lost to its
//   neighbours, so the buffers have to hold the old cells that are still needed. Afterwards every
//   cell of a is the NextCell of the grid that a held at the start: the result of the
//   double-buffered step. What up and mid hold at the start and at the end does not matter. The
//   grid may have 0 rows or 0 columns.
//   The BANNED names block the short ways around the buffers: no other array (new), no simple copy
//   of the rows in sequences (seq, the empty sequence [] to start one from, and .. as in up[..]),
//   and no `|` or `<-`, which rules out the aggregate statement
//   `forall i, j | ... { a[i, j] := ...; }`, where Dafny itself first stores all the new values.
//   This also bans `||` and `|g|`, which are not needed: write an if-expression, a.Length0, Rect.
//   The checker cannot block every way: a second grid hidden in recursion, or in a sequence built
//   cell by cell, can still pass, because the spec sees only the final cells. That is not the
//   exercise: use loops and the two buffers.
//   N8 is opaque: outside a `reveal N8();` the verifier knows nothing about its body, so methods
//   that do not count neighbours are not slowed down by the formula.
// BANNED: new, seq, [], .., |, <-
//
// GUIDE
//   Entries R1–R9, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used, the milestones
//   included.

// BEGIN SPEC
// A grid value: a sequence of rows, true = alive.
type Cells = seq<seq<bool>>

// g is a grid of h rows with w cells each.
ghost predicate Rect(g: Cells, h: int, w: int)
{
  |g| == h && forall r :: 0 <= r < h ==> |g[r]| == w
}

// The grid value that the array a holds now.
ghost function Grid(a: array2<bool>): Cells
  reads a
  ensures Rect(Grid(a), a.Length0, a.Length1)
{
  seq(a.Length0, i requires 0 <= i < a.Length0 reads a =>
    seq(a.Length1, j requires 0 <= j < a.Length1 reads a => a[i, j]))
}

function Bit(b: bool): int { if b then 1 else 0 }

// 1 if the cell (i, j) of g is alive, else 0. Every cell outside g is dead.
ghost function At(g: Cells, i: int, j: int): int
{
  if 0 <= i < |g| && 0 <= j < |g[i]| then Bit(g[i][j]) else 0
}

// The number of live cells among the 8 neighbours of (i, j).
ghost opaque function N8(g: Cells, i: int, j: int): int
{
  At(g, i - 1, j - 1) + At(g, i - 1, j) + At(g, i - 1, j + 1) +
  At(g, i, j - 1) + At(g, i, j + 1) +
  At(g, i + 1, j - 1) + At(g, i + 1, j) + At(g, i + 1, j + 1)
}

// The Life rule, B3/S23: born with 3 live neighbours, survives with 2 or 3.
function Rule(alive: bool, n: int): bool
{
  n == 3 || (alive && n == 2)
}

// The cell (i, j) one generation after g.
ghost function NextCell(g: Cells, i: int, j: int): bool
{
  Rule(At(g, i, j) == 1, N8(g, i, j))
}
// END SPEC

/* SKELETON · StepInPlace
  The design. Work row by row from the top, and left to right in a row. When you stand at (i, j),
  the cells you have passed are new and the others are still old. Of the 8 old neighbours, those
  in row i + 1 are still in a. Row i - 1 is gone, and so is the left neighbour in row i. So one
  buffer holds the old row i - 1, and the other the old row i, saved before row i is rewritten.
  The milestones after StepInPlace split this into two predicates and three methods. Each is
  optional: change or delete it. Fill the two predicates FIRST: they are your invariants, and the
  contracts of the three methods are written with them.
  Milestones:
  1. Holds(buf, g, i): the buffer buf holds row i of g, cell by cell. Say it with Bit on the
     side of buf and At on the side of g: At is 0 outside g, so Holds(buf, g, -1) says that every
     cell of buf is dead.                                                                    R7
  2. Swept(a, g, i, j): how far the pass has got. It has two parts, about ALL cells of a: which
     cells are new (say it with NextCell), and which are old. Take care of row i, which is
     partly new; Swept(a, g, i, 0) must say that no cell of row i is new.            R2, R7, R9
  3. LoadRow: one loop that copies row i of a into buf, with the invariant that the part copied
     so far is right.                                                                        W2
  4. Neighbours: add up the 8 cells, each from the place that still holds the OLD value.
     Next to a border some of them do not exist: read only under a guard.                R3, R4
     N8 is opaque, so reveal it here, and only here.                                         R5
  5. SweepRow: one loop over the columns with Swept as its invariant. The body counts with
     Neighbours, then writes one cell with Rule.                                         R2, R7
  Then StepInPlace:
  6. A ghost variable for the grid at the start; pass it to every helper. In a helper,
     old(Grid(a)) would mean the grid at the helper's own start, which is half new.          R6
  7. Two references of your own, one to each buffer, because they are going to trade places.
     The row above row 0 is dead, but up may hold anything: clear one buffer, by a loop that
     says which array it modifies.                                                       R1, W1
  8. The loop over the rows. Three invariants: the two references are the two buffers, in one
     order or the other; what the one for the row above holds; how far the pass has got.
                                                                                     R7, R8, W2
  9. In the body: save row i, rewrite row i, trade the two references. What was row i is then
     the row above row i + 1, and the other buffer is free to be overwritten.            R8, W2
  Checkpoints, one change each, on the reference solution. "Not maintained" stands for "this
  invariant could not be proved to be maintained by the loop", "postcondition" for "a
  postcondition could not be proved on this return path", "precondition" for "a precondition for
  this call could not be proved".
  - The stub: two errors, the postconditions of StepInPlace and of Neighbours. LoadRow and
    SweepRow pass while both predicates are `true`: that means nothing yet.
  - Swept without its part about the old cells: not maintained in LoadRow, and the postcondition
    of Neighbours.
  - Neighbours without the reveal, or with the left neighbour read from a: its postcondition.
    Without the guard on the column to the left: "index out of range". Without the guard on the
    row below: "index 0 out of range".
  - SweepRow without its invariant: its postcondition, and a precondition at the Neighbours call.
  - No clearing loop: "this loop invariant could not be proved on entry", on the invariant about
    the row above. A clearing loop without its modifies clause: the same message, on Swept.
  - The start of g: Grid(a) passed to SweepRow instead of the ghost variable: three errors, not
    maintained on Swept and two preconditions at that call.
  - No trade at the end of the body: not maintained, on the invariant about the row above.
  - Without the invariant about the two references: four errors at the two calls, the first
    "call might violate context's modifies clause".
  - All of it in one method, with no helper methods, and a modifies clause on each of the two
    inner loops: "Verification out of resource (StepInPlace)". Without those two clauses you see
    invariant errors instead, among them Swept "could not be proved on entry" (R1).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method StepInPlace(a: array2<bool>, up: array<bool>, mid: array<bool>)
  requires up.Length == mid.Length == a.Length1
  requires up != mid
  modifies a, up, mid
  ensures forall i, j :: 0 <= i < a.Length0 && 0 <= j < a.Length1 ==>
    a[i, j] == NextCell(old(Grid(a)), i, j)
// END SPEC
{
  ghost var g := Grid(a);
  var above, cur := up, mid;
  for c := 0 to above.Length
    modifies above              // WHY: else the loop forgets a
    invariant forall k :: 0 <= k < c ==> !above[k]
  {
    above[c] := false;
  }
  for i := 0 to a.Length0
    invariant {above, cur} == {up, mid}
    invariant Holds(above, g, i - 1)
    invariant Swept(a, g, i, 0)
  {
    LoadRow(a, i, cur, g);
    SweepRow(a, above, cur, i, g);
    above, cur := cur, above;
  }
}

// MILESTONE (optional: change or delete; LoadRow, Neighbours and SweepRow use Holds)
// buf holds row i of the grid value g; the rows outside g are all dead.
ghost predicate Holds(buf: array<bool>, g: Cells, i: int)
  reads buf
{
  forall c :: 0 <= c < buf.Length ==> Bit(buf[c]) == At(g, i, c)
}

// MILESTONE (optional: change or delete; LoadRow, Neighbours and SweepRow use Swept)
// The sweep over a, row by row and from left to right, stands at (i, j).
ghost predicate Swept(a: array2<bool>, g: Cells, i: int, j: int)
  reads a
{
  forall r, c :: 0 <= r < a.Length0 && 0 <= c < a.Length1 ==>
    a[r, c] == if (if r == i then c < j else r < i) then NextCell(g, r, c) else At(g, r, c) == 1
}

// MILESTONE (optional: change or delete)
// Save row i of a, which is still old, in buf.
method LoadRow(a: array2<bool>, i: int, buf: array<bool>, ghost g: Cells)
  requires 0 <= i < a.Length0 && buf.Length == a.Length1
  requires Swept(a, g, i, 0)
  modifies buf
  ensures Holds(buf, g, i)
{
  for c := 0 to buf.Length
    invariant forall k :: 0 <= k < c ==> Bit(buf[k]) == At(g, i, k)
  {
    buf[c] := a[i, c];
  }
}

// MILESTONE (optional: change or delete)
// Count the live OLD neighbours of (i, j) in the middle of the sweep.
method Neighbours(a: array2<bool>, above: array<bool>, cur: array<bool>, i: int, j: int, ghost g: Cells)
  returns (n: int)
  requires Rect(g, a.Length0, a.Length1) && above.Length == cur.Length == a.Length1
  requires 0 <= i < a.Length0 && 0 <= j < a.Length1
  requires Holds(above, g, i - 1) && Holds(cur, g, i) && Swept(a, g, i, j)
  ensures n == N8(g, i, j)
{
  reveal N8();
  n := Bit(above[j]);
  if 0 < j { n := n + Bit(above[j - 1]) + Bit(cur[j - 1]); }
  if j + 1 < a.Length1 { n := n + Bit(above[j + 1]) + Bit(cur[j + 1]); }
  if i + 1 < a.Length0 {
    n := n + Bit(a[i + 1, j]);
    if 0 < j { n := n + Bit(a[i + 1, j - 1]); }
    if j + 1 < a.Length1 { n := n + Bit(a[i + 1, j + 1]); }
  }
}

// MILESTONE (optional: change or delete)
// Rewrite row i.
method SweepRow(a: array2<bool>, above: array<bool>, cur: array<bool>, i: int, ghost g: Cells)
  requires Rect(g, a.Length0, a.Length1) && above.Length == cur.Length == a.Length1
  requires 0 <= i < a.Length0
  requires Holds(above, g, i - 1) && Holds(cur, g, i) && Swept(a, g, i, 0)
  modifies a
  ensures Swept(a, g, i + 1, 0)
{
  for j := 0 to a.Length1
    invariant Swept(a, g, i, j)
  {
    var n := Neighbours(a, above, cur, i, j, g);
    a[i, j] := Rule(cur[j], n);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The hard part is to say what a holds in the middle of the pass (R2 in two dimensions) and what
    each buffer holds (R3 with a row in place of a number). Those are Swept and Holds. Write them
    before any code; then every loop has one of them, or a part of one, as its invariant.
H2. Holds: for every column c of buf, Bit of the cell in buf is At of g in row i. Swept: for every
    cell (r, c) of a, it is NextCell if (r, c) comes before (i, j) in reading order, else the
    old cell. "Before" is an if-expression (R9): in row i compare the columns, in the other rows
    the row numbers. In Neighbours three neighbours come from the buffer above, two from the buffer cur
    and three from a (R4). StepInPlace: clear, then per row LoadRow, SweepRow, and a trade as in
    W2, with R8's set equation as an invariant.
H3. Holds:  forall c :: 0 <= c < buf.Length ==> Bit(buf[c]) == At(g, i, c)
    Swept:  forall r, c :: 0 <= r < a.Length0 && 0 <= c < a.Length1 ==> a[r, c] ==
              if (if r == i then c < j else r < i) then NextCell(g, r, c) else At(g, r, c) == 1
    StepInPlace, with ghost var g := Grid(a); var above, cur := up, mid; and above cleared:
      invariant {above, cur} == {up, mid}
      invariant Holds(above, g, i - 1)
      invariant Swept(a, g, i, 0)
    Neighbours starts with reveal N8(); n := Bit(above[j]); and goes on, for example, with
      if 0 < j { n := n + Bit(above[j - 1]) + Bit(cur[j - 1]); }
*/
