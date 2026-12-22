// H159 | The HPP lattice gas conserves mass and momentum exactly | 60-120 min | sum over a grid, cyclic shift of a sum, function-typed parameter, congruence of sums, linearity of a sum, sequence comprehension, slice extensionality, forall statement, milestones, cellular automaton, lattice gas
// GOAL
//   A lattice gas is a cellular automaton for a fluid: particles of mass 1 sit in the cells of a
//   grid and all move at once, in discrete steps. In the HPP model (Hardy, de Pazzis and Pomeau,
//   1973) every particle flies north, east, south or west, one cell per step. A Cell has one bool,
//   called a channel, per direction: is there a particle here that flies that way? So a cell holds
//   0 to 4 particles, never two with the same direction.
//   One step has two phases. Collide: two particles that meet head-on, alone in their cell, turn
//   by 90 degrees (north + south becomes east + west, and back); every other cell stays as it is.
//   Stream: every particle moves on to the next cell in its direction. A grid g has h rows of w
//   cells; row 0 is the north edge and column 0 the west edge. It is a torus: a particle that
//   leaves at one edge comes back in at the opposite edge (Wrap).
//   A quantity is a function q from a cell to an int, and Total(g, q) adds q up over the grid.
//   Three quantities matter: Mass counts the particles of a cell, Px is its momentum to the east
//   (particles flying east minus those flying west), Py its momentum to the north.
//   Prove Conserve: a step changes none of the three totals. It is an exact integer equation, so by
//   induction it holds for any number of steps: the gas never leaks and never drifts, unlike a
//   floating-point fluid solver. It is not a statement about single cells: one step does change
//   the mass and the momentum of a cell.
//   The four lemmas before Conserve are MILESTONES: helpers that you prove, change or delete.
//
// GUIDE
//   Entries R1–R8, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Conserve below has a SKELETON: the order in which those entries are used, milestones included.

// BEGIN SPEC
// The four channels: is there a particle flying north, east, south, west?
datatype Cell = Cell(n: bool, e: bool, s: bool, w: bool)

type Grid = seq<seq<Cell>>

// g has h rows with w cells each.
ghost predicate Rect(g: Grid, h: int, w: int)
{
  |g| == h && forall i :: 0 <= i < h ==> |g[i]| == w
}

// The torus: an index just outside 0 .. n - 1 comes back in on the other side.
function Wrap(i: int, n: int): int
  requires -n <= i < 2 * n
{
  if i < 0 then i + n else if i >= n then i - n else i
}

// A head-on pair, alone in its cell, turns by 90 degrees. Nothing else changes.
function Collide(c: Cell): Cell
{
  if c == Cell(true, false, true, false) then Cell(false, true, false, true)
  else if c == Cell(false, true, false, true) then Cell(true, false, true, false)
  else c
}

// Phase 1: every cell collides on its own. opaque: a proof sees this body only after
// reveal CollideAll(); without it, it knows only the ensures. The same goes for Stream.
opaque ghost function CollideAll(g: Grid, h: int, w: int): Grid
  requires h > 0 && w > 0 && Rect(g, h, w)
  ensures Rect(CollideAll(g, h, w), h, w)
{
  seq(h, i requires 0 <= i < h => seq(w, j requires 0 <= j < w => Collide(g[i][j])))
}

// Who arrives in cell (i, j)? The north-flyer of the cell to the south, the east-flyer of the cell
// to the west, and so on.
ghost function Incoming(g: Grid, h: int, w: int, i: int, j: int): Cell
  requires h > 0 && w > 0 && Rect(g, h, w)
  requires 0 <= i < h && 0 <= j < w
{
  Cell(g[Wrap(i + 1, h)][j].n, g[i][Wrap(j - 1, w)].e,
       g[Wrap(i - 1, h)][j].s, g[i][Wrap(j + 1, w)].w)
}

// Phase 2: every particle moves one cell.
opaque ghost function Stream(g: Grid, h: int, w: int): Grid
  requires h > 0 && w > 0 && Rect(g, h, w)
  ensures Rect(Stream(g, h, w), h, w)
{
  seq(h, i requires 0 <= i < h => seq(w, j requires 0 <= j < w => Incoming(g, h, w, i, j)))
}

ghost function Step(g: Grid, h: int, w: int): Grid
  requires h > 0 && w > 0 && Rect(g, h, w)
{
  Stream(CollideAll(g, h, w), h, w)
}

// q added up over one row, and over all rows. Both take the last element off.
ghost function RowSum(r: seq<Cell>, q: Cell -> int): int
{
  if r == [] then 0 else RowSum(r[..|r| - 1], q) + q(r[|r| - 1])
}

ghost function Total(g: Grid, q: Cell -> int): int
{
  if g == [] then 0 else Total(g[..|g| - 1], q) + RowSum(g[|g| - 1], q)
}

function B(b: bool): int { if b then 1 else 0 }

// The three quantities.
function Mass(c: Cell): int { B(c.n) + B(c.e) + B(c.s) + B(c.w) }
function Px(c: Cell): int { B(c.e) - B(c.w) }
function Py(c: Cell): int { B(c.n) - B(c.s) }
// END SPEC

// ---- Given, outside the spec: definitions for the milestones (change them if you like) -------

// One quantity per channel. Named functions, so that Total(g, InN) can be written.
function InN(c: Cell): int { B(c.n) }
function InE(c: Cell): int { B(c.e) }
function InS(c: Cell): int { B(c.s) }
function InW(c: Cell): int { B(c.w) }

ghost function Sum(s: seq<int>): int { if s == [] then 0 else Sum(s[..|s| - 1]) + s[|s| - 1] }

// s moved around its circle by one place: every place takes the value of the place before it
// (FromPrev) or after it (FromNext). Both are opaque, too.
opaque ghost function FromPrev(s: seq<int>): seq<int>
  ensures |FromPrev(s)| == |s|
{
  seq(|s|, j requires 0 <= j < |s| => s[Wrap(j - 1, |s|)])
}

opaque ghost function FromNext(s: seq<int>): seq<int>
  ensures |FromNext(s)| == |s|
{
  seq(|s|, j requires 0 <= j < |s| => s[Wrap(j + 1, |s|)])
}

// ---- Milestones ------------------------------------------------------------------------------

// MILESTONE (optional: change or delete)
// Every total is a combination of the four channel totals.
lemma Linear(g: Grid)
  ensures Total(g, Mass) == Total(g, InN) + Total(g, InE) + Total(g, InS) + Total(g, InW)
  ensures Total(g, Px) == Total(g, InE) - Total(g, InW)
  ensures Total(g, Py) == Total(g, InN) - Total(g, InS)
{
  if g != [] {
    Linear(g[..|g| - 1]);
    RowLinear(g[|g| - 1]);
  }
}

// MILESTONE (optional: change or delete)
// A quantity that Collide keeps in every single cell keeps its total.
lemma CollideTotal(g: Grid, h: int, w: int, q: Cell -> int)
  requires h > 0 && w > 0 && Rect(g, h, w)
  requires forall c: Cell :: q(Collide(c)) == q(c)
  ensures Total(CollideAll(g, h, w), q) == Total(g, q)
{
  var k := CollideAll(g, h, w);
  forall i | 0 <= i < h ensures RowSum(k[i], q) == RowSum(g[i], q) {
    reveal CollideAll();
    SameRow(k[i], g[i], q);
  }
  SameRows(k, g, q);
}

// MILESTONE (optional: change or delete)
// Moving a list around its circle keeps its sum.
lemma ShiftSum(s: seq<int>)
  ensures Sum(FromPrev(s)) == Sum(s)
  ensures Sum(FromNext(s)) == Sum(s)
{
  if s != [] {
    var n := |s| - 1;
    assert FromPrev(s) == [s[n]] + s[..n] by { reveal FromPrev(); }
    SumConcat([s[n]], s[..n]);
    assert FromNext(s) == s[1..] + [s[0]] by { reveal FromNext(); }
    assert s == [s[0]] + s[1..];
    SumConcat([s[0]], s[1..]);
  }
}

// MILESTONE (optional: change or delete)
// Streaming keeps the number of particles in each channel.
lemma StreamChannels(g: Grid, h: int, w: int)
  requires h > 0 && w > 0 && Rect(g, h, w)
  ensures Total(Stream(g, h, w), InN) == Total(g, InN)
  ensures Total(Stream(g, h, w), InE) == Total(g, InE)
  ensures Total(Stream(g, h, w), InS) == Total(g, InS)
  ensures Total(Stream(g, h, w), InW) == Total(g, InW)
{
  var t := Stream(g, h, w);
  forall i | 0 <= i < h
    ensures RowSum(t[i], InE) == RowSum(g[i], InE)
    ensures RowSum(t[i], InW) == RowSum(g[i], InW)
    ensures RowSum(t[i], InN) == RowSum(g[Wrap(i + 1, h)], InN)
    ensures RowSum(t[i], InS) == RowSum(g[Wrap(i - 1, h)], InS)
  {
    StreamRow(g, h, w, i);
  }
  SameRows(t, g, InE);
  SameRows(t, g, InW);
  ShiftRows(g, t, InN);
  ShiftRows(g, t, InS);
}

/* SKELETON · Conserve
  The milestones are the plan: a collision keeps the total of a quantity because it keeps it in
  every cell; streaming keeps it because each channel's particles only change places. Prove the
  milestones in any order, or your own versions of them. The proofs need further helper lemmas of
  your own, outside the spec regions. The solution has nine, and two helper functions. Some are one
  induction that Dafny does alone, so their body stays empty; what counts is stating them. The
  others are short.
  1. Linear: first the same three equations for one row (a helper). Then the grid, by induction:
     the last row needs a call of that helper.                                                 R8
  2. CollideTotal: two helpers. Two rows whose cells have the same q-value at every index have the
     same RowSum; two grids whose rows have the same RowSum have the same Total. Then compare
     CollideAll(g, h, w) with g row by row, in a forall statement.                     R2, R3, W2
  3. ShiftSum: a list moved around its circle is two pieces of the list in the other order. Write
     both FromPrev(s) and FromNext(s) as a sum of two pieces. You need the Sum of a + b, by
     induction. The empty list is a case of its own.                                   R4, R5, R6
  4. StreamChannels: look at row i of the streamed grid.
     a. East and west channels come from row i itself, moved around by one place. So the RowSum
        is the same. ShiftSum speaks about a seq<int>, so you need a function for the list of the
        numbers in a row, a lemma that a RowSum is the Sum of that list, and a shift lemma for
        rows that uses both, for each direction.                                           R7, W1
     b. North and south channels come from the row below or above, not moved. So the RowSum is
        that of the neighbour row (helper of step 2), and it is the list of the row sums that
        moves around: the same argument once more, for Total, with a function, a lemma and shift
        lemmas of its own.                                                             R3, R7, W1
  5. Conserve: name the grid after the collisions. CollideTotal for each quantity: its requires,
     a statement about all 16 cells, needs nothing from you. StreamChannels for the grid you
     named, and Linear for the grids on both sides of Stream.                              R1, R8
  Checkpoints. "Postcondition error" is "a postcondition could not be proved on this return path".
  The stub as given: 13 errors, all of them postcondition errors, one for each ensures. The rest
  are each one change to the solution.
    Linear without the call for the last row: three postcondition errors.
    CollideTotal without reveal CollideAll(): one error, "a precondition for this call could not
    be proved", at the call of the row helper. Without that call: one error, "possible violation
    of postcondition of forall statement".
    ShiftSum without any one of the solution's asserts or calls: one postcondition error, at the
    FromPrev or the FromNext line. Your version may have lines that are not needed: the call of the
    a + b lemma where b is a single number (Sum takes the last number off by itself), the assert
    that goes with it, and asserts for the empty list. Without those there is no error.
    StreamChannels without reveal Stream() where row i is compared: three errors, "a precondition
    for this call could not be proved", at the calls of the row helpers. There are four such calls,
    one per channel, and all lack the same fact; but an error at one call can keep a later one from
    being reported. With the calls in another order there were two to four errors.
    Conserve without one of the three CollideTotal calls: one postcondition error, at that
    quantity. Without StreamChannels, or without one of the two calls of Linear: three.
    In step 4 a missing piece can show as "Verification out of resource" instead, or as "timed out"
    on a busy machine. A shift lemma with nothing missing can end that way, too, more likely for
    FromNext than for FromPrev. For both cases see Traps in the cheatsheet.
  The recursive calls in Linear and in the sum lemmas can be left out: Dafny's automatic
  induction supplies them.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
// One step of the gas changes neither the mass nor the momentum of the grid.
lemma Conserve(g: Grid, h: int, w: int)
  requires h > 0 && w > 0 && Rect(g, h, w)
  ensures Total(Step(g, h, w), Mass) == Total(g, Mass)
  ensures Total(Step(g, h, w), Px) == Total(g, Px)
  ensures Total(Step(g, h, w), Py) == Total(g, Py)
// END SPEC
{
  var k := CollideAll(g, h, w);
  CollideTotal(g, h, w, Mass);
  CollideTotal(g, h, w, Px);
  CollideTotal(g, h, w, Py);
  StreamChannels(k, h, w);
  Linear(k);
  Linear(Stream(k, h, w));
}

// ---- Helpers of this solution ----------------------------------------------------------------

lemma RowLinear(r: seq<Cell>)
  ensures RowSum(r, Mass) == RowSum(r, InN) + RowSum(r, InE) + RowSum(r, InS) + RowSum(r, InW)
  ensures RowSum(r, Px) == RowSum(r, InE) - RowSum(r, InW)
  ensures RowSum(r, Py) == RowSum(r, InN) - RowSum(r, InS)
{
}

// The same q-values at every index give the same sum, for rows and then for grids.
lemma SameRow(r: seq<Cell>, t: seq<Cell>, q: Cell -> int)
  requires |r| == |t| && forall j :: 0 <= j < |r| ==> q(r[j]) == q(t[j])
  ensures RowSum(r, q) == RowSum(t, q)
{
}

lemma SameRows(g: Grid, t: Grid, q: Cell -> int)
  requires |g| == |t| && forall i :: 0 <= i < |g| ==> RowSum(g[i], q) == RowSum(t[i], q)
  ensures Total(g, q) == Total(t, q)
{
}

lemma SumConcat(s: seq<int>, t: seq<int>)
  ensures Sum(s + t) == Sum(s) + Sum(t)
{
  if t == [] {
    assert s + t == s;
  } else {
    assert (s + t)[..|s + t| - 1] == s + t[..|t| - 1];
    SumConcat(s, t[..|t| - 1]);
  }
}

// RowSum and Total as the Sum of a list of ints, the form that ShiftSum speaks about.
ghost function Values(r: seq<Cell>, q: Cell -> int): seq<int>
{
  seq(|r|, j requires 0 <= j < |r| => q(r[j]))
}

ghost function RowSums(g: Grid, q: Cell -> int): seq<int>
{
  seq(|g|, i requires 0 <= i < |g| => RowSum(g[i], q))
}

lemma RowSumIsSum(r: seq<Cell>, q: Cell -> int)
  ensures RowSum(r, q) == Sum(Values(r, q))
{
  if r != [] {
    RowSumIsSum(r[..|r| - 1], q);
    assert Values(r, q)[..|r| - 1] == Values(r[..|r| - 1], q);
  }
}

lemma TotalIsSum(g: Grid, q: Cell -> int)
  ensures Total(g, q) == Sum(RowSums(g, q))
{
  if g != [] {
    TotalIsSum(g[..|g| - 1], q);
    assert RowSums(g, q)[..|g| - 1] == RowSums(g[..|g| - 1], q);
  }
}

// t reads its q-values one place further along r, in one direction or the other. Then the same for
// whole rows, compared by their sums.
lemma ShiftRow(r: seq<Cell>, t: seq<Cell>, q: Cell -> int)
  requires |t| == |r|
  requires || (forall j :: 0 <= j < |r| ==> q(t[j]) == q(r[Wrap(j - 1, |r|)]))
           || (forall j :: 0 <= j < |r| ==> q(t[j]) == q(r[Wrap(j + 1, |r|)]))
  ensures RowSum(t, q) == RowSum(r, q)
{
  var v := Values(r, q);
  assert Values(t, q) == FromPrev(v) || Values(t, q) == FromNext(v) by {
    reveal FromPrev();
    reveal FromNext();
  }
  ShiftSum(v);
  RowSumIsSum(r, q);
  RowSumIsSum(t, q);
}

lemma ShiftRows(g: Grid, t: Grid, q: Cell -> int)
  requires |t| == |g|
  requires || (forall i :: 0 <= i < |g| ==> RowSum(t[i], q) == RowSum(g[Wrap(i - 1, |g|)], q))
           || (forall i :: 0 <= i < |g| ==> RowSum(t[i], q) == RowSum(g[Wrap(i + 1, |g|)], q))
  ensures Total(t, q) == Total(g, q)
{
  var v := RowSums(g, q);
  assert RowSums(t, q) == FromPrev(v) || RowSums(t, q) == FromNext(v) by {
    reveal FromPrev();
    reveal FromNext();
  }
  ShiftSum(v);
  TotalIsSum(g, q);
  TotalIsSum(t, q);
}

// Row i after streaming: its east and west channels come from row i itself, moved around by one
// place; its north and south channels come from a neighbour row, unmoved.
lemma StreamRow(g: Grid, h: int, w: int, i: int)
  requires h > 0 && w > 0 && Rect(g, h, w) && 0 <= i < h
  ensures RowSum(Stream(g, h, w)[i], InE) == RowSum(g[i], InE)
  ensures RowSum(Stream(g, h, w)[i], InW) == RowSum(g[i], InW)
  ensures RowSum(Stream(g, h, w)[i], InN) == RowSum(g[Wrap(i + 1, h)], InN)
  ensures RowSum(Stream(g, h, w)[i], InS) == RowSum(g[Wrap(i - 1, h)], InS)
{
  reveal Stream();
  var r := Stream(g, h, w)[i];
  ShiftRow(g[i], r, InE);
  ShiftRow(g[i], r, InW);
  SameRow(r, g[Wrap(i + 1, h)], InN);
  SameRow(r, g[Wrap(i - 1, h)], InS);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not compare the grid before and after a step cell by cell: cells do change. Take the two
    phases apart, with a name k for the grid after the collisions. Collisions turn particles, so
    they do not keep the channel totals, only the totals of Mass, Px and Py (R3). Streaming k keeps
    the four channel totals. Follow one channel from k to Stream(k, h, w): the north-flyers of row
    i + 1 of k are the north-flyers of row i after streaming, and an east-flyer stays in its row.
    So every list that ShiftSum has to speak about is a list of ints: the q-values of one row, or
    the row sums of the grid (R7).
H2. Helpers: the Mass, Px and Py equations for a row (R8); equal q-values give equal RowSums, equal
    RowSums give equal Totals (R3); Sum(s + t) == Sum(s) + Sum(t) (R4); RowSum(r, q) is the Sum of
    the list of the values q(r[j]), and Total(g, q) is the Sum of the list of the row sums (R7).
    From these, two shift lemmas in the style of W1: if q(t[j]) == q(r[Wrap(j - 1, |r|)]) for every
    j, or the same with j + 1, then RowSum(t, q) == RowSum(r, q); and the same for grids and row
    sums. If such a lemma has all its steps and still runs out of resource, move the equation of
    the two lists into a lemma of its own (Traps in the cheatsheet).
    StreamChannels is then a forall statement over the rows with four calls, and four calls after
    it (W2).
H3. ShiftSum, with n == |s| - 1:  FromPrev(s) == [s[n]] + s[..n]     FromNext(s) == s[1..] + [s[0]]
      each by { reveal … }, then the lemma about Sum(a + b); s itself is [s[0]] + s[1..].
    StreamChannels, for row i, with t == Stream(g, h, w):
      RowSum(t[i], InE) == RowSum(g[i], InE)                   (shift lemma for rows; InW too)
      RowSum(t[i], InN) == RowSum(g[Wrap(i + 1, h)], InN)      (equal values; InS with i - 1)
    Conserve:  var k := CollideAll(g, h, w);  CollideTotal(g, h, w, Mass);  … Px, Py;
      StreamChannels(k, h, w);  Linear(k);  Linear(Stream(k, h, w));
*/
