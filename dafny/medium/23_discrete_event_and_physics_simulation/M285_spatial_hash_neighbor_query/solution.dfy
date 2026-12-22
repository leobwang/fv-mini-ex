// M285 | Uniform-grid neighbour query is complete when the cell size covers the radius | 15-20 min | division by a symbolic divisor, nonlinear monotonicity, your own helper lemmas, forall statement, exists witness over several variables, broad-phase collision
// GOAL
//   A particle simulation asks again and again: which particles lie within distance r of the point
//   q? Testing all of them is slow, so the engine keeps a uniform grid (a spatial hash): the plane
//   is cut into square cells of side C, and the map grid gives, for a cell, the set of the
//   particles in it. Particle i is at pos[i], with integer coordinates.
//   CellOf(v, C) = v / C, rounded down (also for negative v), is the cell number of a coordinate,
//   and the cell of a point is the pair (CellOf(x, C), CellOf(y, C)). GridOK says that every stored
//   bucket (the set of one cell) holds exactly the particles of its cell; Complete says that every
//   particle's cell is stored. A cell that is not stored counts as empty.
//   InRadius compares squares, so there is no square root: with dx and dy the differences of the
//   coordinates, dx * dx + dy * dy <= r * r. A particle at distance exactly r is a neighbour.
//   Query looks only into the 3 x 3 block of cells around q's cell, and tests the distance for the
//   particles it finds there.
//   QueryExact: if a cell is at least as wide as the radius (r <= C), Query returns exactly the
//   particles within distance r of q: none is missed and none is wrong.
//   TooSmallCells: with cells narrower than the radius it can miss one. Exhibit particles, a
//   correct and complete grid, a cell size C < r, a point q and a neighbour i that Query does not
//   return.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// A particle's position, or the point of a query.
datatype P = P(x: int, y: int)

function Sq(v: int): int
{
  v * v
}

// p is at distance at most r from q.
predicate InRadius(p: P, q: P, r: int)
{
  Sq(p.x - q.x) + Sq(p.y - q.y) <= Sq(r)
}

// The number of the cell, along one axis, that holds the coordinate v.
function CellOf(v: int, C: int): int
  requires 0 < C
{
  v / C
}

// Every stored bucket holds exactly the particles of its cell.
ghost predicate GridOK(pos: seq<P>, grid: map<(int, int), set<int>>, C: int)
  requires 0 < C
{
  forall c | c in grid :: forall i ::
    i in grid[c] <==> 0 <= i < |pos| && c == (CellOf(pos[i].x, C), CellOf(pos[i].y, C))
}

// Every particle's cell is stored.
ghost predicate Complete(pos: seq<P>, grid: map<(int, int), set<int>>, C: int)
  requires 0 < C
{
  forall i :: 0 <= i < |pos| ==> (CellOf(pos[i].x, C), CellOf(pos[i].y, C)) in grid
}

// The particles of cell (cx, cy); none if the cell is not stored.
function Bucket(grid: map<(int, int), set<int>>, cx: int, cy: int): set<int>
{
  if (cx, cy) in grid then grid[(cx, cy)] else {}
}

// The particles within distance r of q, among those in the nine cells around q.
function Query(pos: seq<P>, grid: map<(int, int), set<int>>, C: int, r: int, q: P): set<int>
  requires 0 < C && GridOK(pos, grid, C)
{
  var cx, cy := CellOf(q.x, C), CellOf(q.y, C);
  var near :=
    Bucket(grid, cx - 1, cy - 1) + Bucket(grid, cx, cy - 1) + Bucket(grid, cx + 1, cy - 1) +
    Bucket(grid, cx - 1, cy)     + Bucket(grid, cx, cy)     + Bucket(grid, cx + 1, cy) +
    Bucket(grid, cx - 1, cy + 1) + Bucket(grid, cx, cy + 1) + Bucket(grid, cx + 1, cy + 1);
  set i | i in near && InRadius(pos[i], q, r)
}
// END SPEC

/* SKELETON · QueryExact
  1. The <==> is two claims. "Whatever Query returns is a neighbour" needs nothing written. For
     "no neighbour is missed", take an arbitrary neighbour i with a forall statement, and prove
     that it is in Query( … ).                                                              R3, W1
  2. Inside: i is returned as soon as its cell is one of the nine. That is a claim about each axis
     alone: the cell numbers of pos[i] and q differ by at most one. State it once, as a lemma of
     your own about two coordinates (outside the spec regions, after QueryExact's body, say), and
     call it for x and for y. Which nine cells there are needs nothing written.             R2, W1
  3. Your lemma knows the squares only: the square of this axis's difference plus the square of
     the other one is at most the square of r. Two steps lead to the cells, each worth a small
     lemma of its own:
     a. from squares to numbers: the difference is at most r. Prove this side only: it verifies
        with an empty body. The other side is the same lemma for the opposite difference.        R2
     b. from numbers to cells: if u is at most C to the right of v, then u's cell is at most one
        to the right of v's. Write the bound and the claim as sums, … <= … + …, with no minus
        sign. Assume it is two or more, and compare the products of C with the two cell numbers.
        Again one side only, and call it both ways.                                         R1, R2
  Checkpoints. "Verification out of resource" points at a lemma, not at a line: the verifier gave
  up searching. You see it on QueryExact for the empty body (the stub), for the forall statement
  with an empty body, and with the call for one axis only. You see it on your axis lemma when any one
  of its four calls (3a and 3b, twice each) is missing, and on the lemma of 3b when the case
  "two or more" is there without the product fact. If the lemma of 3b still runs out with the
  product fact there, the wording is the likely obstacle, not your plan: a claim that u's cell
  minus v's is at most 1, for example, says the same and runs out. Use sums, or assert the three
  facts listed in cheatsheet.md under Traps. "A postcondition could not be proved on this return
  path" is what 3b gives with an empty body, and 3a with both sides in one ensures.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma QueryExact(pos: seq<P>, grid: map<(int, int), set<int>>, C: int, r: int, q: P)
  requires 0 < C && 0 <= r <= C
  requires GridOK(pos, grid, C) && Complete(pos, grid, C)
  ensures forall i :: i in Query(pos, grid, C, r, q) <==> 0 <= i < |pos| && InRadius(pos[i], q, r)
// END SPEC
{
  forall i | 0 <= i < |pos| && InRadius(pos[i], q, r)
    ensures i in Query(pos, grid, C, r, q)
  {
    AxisNear(pos[i].x, q.x, pos[i].y - q.y, C, r);
    AxisNear(pos[i].y, q.y, pos[i].x - q.x, C, r);
  }
}

// One axis: u and v are the coordinates of the two points, w their difference on the other axis.
lemma AxisNear(u: int, v: int, w: int, C: int, r: int)
  requires 0 < C && 0 <= r <= C
  requires Sq(u - v) + Sq(w) <= Sq(r)
  ensures -1 <= CellOf(u, C) - CellOf(v, C) <= 1
{
  Root(u - v, r);
  Root(v - u, r);
  CellStep(u, v, C);
  CellStep(v, u, C);
}

// WHY: one side only. With -r <= d <= r as the ensures the verifier does not find the proof.
lemma Root(d: int, r: int)
  requires 0 <= r && Sq(d) <= Sq(r)
  ensures d <= r
{
}

lemma CellStep(u: int, v: int, C: int)
  requires 0 < C && u <= v + C
  ensures CellOf(u, C) <= CellOf(v, C) + 1
{
  if CellOf(u, C) >= CellOf(v, C) + 2 {
    // u >= C * (cell of v + 2) > v + C
    MulLe(C, CellOf(v, C) + 2, CellOf(u, C));
  }
}

lemma MulLe(c: int, a: int, b: int)
  requires 0 < c && a <= b
  ensures c * a <= c * b
{
}

/* SKELETON · TooSmallCells
  1. One particle is enough. Draw one axis: which cells does the block around q reach, and where is
     the first position beyond them? Take the smallest C there is, and an r that gets there.    R4
  2. Name the particles and the grid with literals: var pos := [ … ]; and
     var grid := map[ … := … ];, a cell (a pair) to a set of indexes. The grid has to be correct
     (GridOK) and to store the particle's cell (Complete).                                      R4
  3. Naming the values is not enough. Assert the two conditions of the exists that are about your
     particle i: it is in the radius, and Query does not return it.                              R4
  Checkpoints. One error each, "a postcondition could not be proved on this return path": the empty
  body (the stub); the names without any assert; an assert about GridOK and Complete alone; an
  assert about Query alone. The message does not say what is missing. If it stays after step 3, a
  condition is false for your values, so assert the others too, one by one: the false one gives
  "assertion might not hold". A particle that the block still reaches gives that on the Query
  assert at once; an empty grid only on an assert of Complete. With a wrong bucket the Query assert
  gives "function precondition could not be proved": Query requires GridOK of your grid.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma TooSmallCells()
  ensures exists pos: seq<P>, grid: map<(int, int), set<int>>, C: int, r: int, q: P, i: int ::
    0 < C < r && 0 <= i < |pos| && GridOK(pos, grid, C) && Complete(pos, grid, C)
    && InRadius(pos[i], q, r) && i !in Query(pos, grid, C, r, q)
// END SPEC
{
  // Cells of side 1: the block around q = (0, 0) ends at x = 1, the particle is at x = 2.
  var pos := [P(2, 0)];
  var grid := map[(2, 0) := {0}];
  var C, r, q, i := 1, 2, P(0, 0), 0;
  assert InRadius(pos[i], q, r) && i !in Query(pos, grid, C, r, q);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. QueryExact: fix one neighbour and one axis. How far apart can the two x coordinates be, and how
    many cell borders fit in between (W1, R2)? TooSmallCells: with cells of side 1, how far from q
    does the 3 x 3 block reach (R4)?
H2. QueryExact: a forall statement over the neighbours (R3), with one call per axis of your axis
    lemma. That lemma goes from squares to -r <= u - v <= r, and from there to the cells, by two
    one-sided lemmas, each called twice (R2). The verifier multiplies no inequality by C for you;
    state the fact and use it (R1):
      lemma MulLe(c: int, a: int, b: int)  requires 0 < c && a <= b  ensures c * a <= c * b
    TooSmallCells: C = 1, r = 2 and one particle at distance 2 from q along an axis (R4).
H3. QueryExact: the axis lemma has
      requires 0 < C && 0 <= r <= C && Sq(u - v) + Sq(w) <= Sq(r)
      ensures -1 <= CellOf(u, C) - CellOf(v, C) <= 1
    with u, v the coordinates of pos[i] and q on this axis and w the difference on the other one.
    Its helpers: Sq(d) <= Sq(r) gives d <= r (for 0 <= r; empty body), and u <= v + C gives
    CellOf(u, C) <= CellOf(v, C) + 1. In the second, under if CellOf(u, C) >= CellOf(v, C) + 2,
    call MulLe with C, CellOf(v, C) + 2 and CellOf(u, C). Keep these sums: the same claims as
    differences can run out of resource.
    TooSmallCells: one assert is enough, InRadius( … ) && i !in Query( … ), at the named values.
    An assert of GridOK && Complete is worth adding only to find out whether the grid is wrong.
*/
