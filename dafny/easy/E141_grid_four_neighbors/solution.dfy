// E141 | Grid neighbours, 4-connected | 2-3 min | datatype Cell, set literal, set comprehension over literal candidates, function ensures with forall, robot planning, 4-connected occupancy grid
// GOAL
//   A planning grid has h rows and w columns (h, w: nat). A cell is Cell(r, c) with integer row r
//   and column c; InGrid(x, h, w) says x lies on the grid (0 <= r < h, 0 <= c < w). Two cells are
//   4-connected neighbours, Adj4(a, b), when one step along a grid axis leads from a to b: same
//   row and columns one apart, or same column and rows one apart (no diagonals). Write the body of
//   Neighbors(x, h, w): the set of all grid cells that are 4-connected neighbours of x, as the
//   ensures states (a member is exactly an InGrid cell y with Adj4(x, y)).
//
// GUIDE
//   Entries R1–R3 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Neighbors
  1. Read the ensures as two goals for every cell y: each member of Neighbors(x, h, w) is on the
     grid and 4-adjacent to x (nothing extra), and each such cell is a member (nothing missing).   R1
  2. Write the candidates down: the four cells one step from x along a grid axis, as a set
     literal of Cell values. Dafny decides membership in it field by field.                       R2
  3. Keep the candidates that lie on the grid: a set comprehension whose range starts with
     `y in <the literal>`, which bounds y, then the InGrid filter. No proof steps are needed.     R3, W1
  Checkpoints. The stub body {}: one error "a postcondition could not be proved on this return
  path", related location the ensures. Only three candidates: the same error. No InGrid filter
  (set y | y in {…}): the same error, plus the warning "Could not find a trigger for this
  quantifier" on the comprehension. The comprehension set y: Cell | InGrid(y, h, w) && Adj4(x, y):
  rejected before verification, "the result of a set comprehension must be finite, but Dafny's
  heuristics can't figure out how to produce a bounded set of values for 'y'".
*/

// BEGIN SPEC
// A grid cell: row r, column c.
datatype Cell = Cell(r: int, c: int)

// x lies on the grid of h rows and w columns.
predicate InGrid(x: Cell, h: nat, w: nat)
{
  0 <= x.r < h && 0 <= x.c < w
}

// 4-connectivity: b is one step from a along a grid axis.
predicate Adj4(a: Cell, b: Cell)
{
  (a.r == b.r && (b.c == a.c - 1 || b.c == a.c + 1)) ||
  (a.c == b.c && (b.r == a.r - 1 || b.r == a.r + 1))
}

function Neighbors(x: Cell, h: nat, w: nat): set<Cell>
  ensures forall y :: y in Neighbors(x, h, w) <==> InGrid(y, h, w) && Adj4(x, y)
// END SPEC
{
  set y | y in {Cell(x.r - 1, x.c), Cell(x.r + 1, x.c), Cell(x.r, x.c - 1), Cell(x.r, x.c + 1)}
        && InGrid(y, h, w)
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Look at W1: Diag is the same kind of function for the four diagonal cells. List the
    candidates as a set literal (R2), then keep the ones on the grid (R3).
H2. The candidates are Cell(x.r - 1, x.c), Cell(x.r + 1, x.c), Cell(x.r, x.c - 1) and
    Cell(x.r, x.c + 1). Filter them with InGrid in a comprehension; the verifier needs no steps.
H3. set y | y in {Cell(x.r - 1, x.c), Cell(x.r + 1, x.c), Cell(x.r, x.c - 1), Cell(x.r, x.c + 1)}
          && InGrid(y, h, w)
*/
