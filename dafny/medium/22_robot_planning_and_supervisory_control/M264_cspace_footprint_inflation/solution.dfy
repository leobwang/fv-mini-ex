// M264 | Configuration space of a square robot | 10-15 min | array2, new array2, nested loops, rectangle invariants, witness assert, ghost predicate with reads, configuration space, robotics
// GOAL
//   A square robot plans on an occupancy grid occ: array2<bool> with occ.Length0 rows and
//   occ.Length1 columns; occ[r, c] == true means cell (r, c) is occupied. A cell is Cell(r, c)
//   (row r, column c, any integers), and Free(occ, x) says x lies inside the grid and is not
//   occupied. The robot covers k by k cells (its footprint, k: nat); its configuration is the cell
//   x under its top-left corner, so it covers rows x.r .. x.r + k - 1 and columns
//   x.c .. x.c + k - 1. FootFree(occ, k, x) says all k * k of those cells are Free. Write two
//   methods. CheckFoot tests one configuration whose footprint lies inside the grid. Inflate
//   builds the configuration-space map cf: a fresh grid of (occ.Length0 - k + 1) by
//   (occ.Length1 - k + 1) entries, every configuration whose footprint fits inside occ, with
//   cf[r, c] == true exactly when FootFree(occ, k, Cell(r, c)). A planner for a one-cell robot run
//   on cf then plans for the k by k robot. Free and FootFree are ghost (specs, invariants and
//   asserts may use them, code may not), so the code reads occ itself.
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The methods below have SKELETONs: the order in which those entries are used.

/* SKELETON · CheckFoot
  1. Two nested loops over the footprint: rows i from x.r to x.r + k, and inside, columns j
     from x.c to x.c + k.                                                                    R1, W1
  2. Two invariants, in index form (the shape of FootFree's body, with x.r + k replaced by i):
       every cell in the rows before i is Free:
         forall a, b :: x.r <= a < i && x.c <= b < x.c + k ==> …                             R1
       every cell of row i before column j is Free:  forall b :: x.c <= b < j ==> …         R1, W1
     The inner loop assigns only j, so the outer invariant needs no restating inside it.
  3. In the body: if occ[i, j] is occupied, name the bad cell with an assert (it is not Free),
     then return false. No bounds test: the requires puts the footprint inside the grid.    R2, W1
  4. After the loops, return true: the outer invariant at i = x.r + k is FootFree's body.    R1
  Checkpoints. Without the R2 assert: "a postcondition could not be proved on this return path"
  at `return false;`, related location the ensures. Without the inner invariant: "this
  invariant could not be proved to be maintained by the loop" on the outer invariant. Without
  the outer invariant (or without both): "a postcondition could not be proved on this return
  path" at `return true;`. Without the occupied test: "this invariant could not be proved to be
  maintained by the loop" on the inner invariant.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
// A grid cell: row r, column c.
datatype Cell = Cell(r: int, c: int)

// x lies inside the occupancy grid occ and is not occupied.
ghost predicate Free(occ: array2<bool>, x: Cell)
  reads occ
{
  0 <= x.r < occ.Length0 && 0 <= x.c < occ.Length1 && !occ[x.r, x.c]
}

// The k-by-k footprint whose top-left cell is x: all of its k * k cells are Free.
ghost predicate FootFree(occ: array2<bool>, k: nat, x: Cell)
  reads occ
{
  forall i, j :: x.r <= i < x.r + k && x.c <= j < x.c + k ==> Free(occ, Cell(i, j))
}

method CheckFoot(occ: array2<bool>, k: nat, x: Cell) returns (ok: bool)
  requires 0 <= x.r && x.r + k <= occ.Length0 && 0 <= x.c && x.c + k <= occ.Length1
  ensures ok <==> FootFree(occ, k, x)
// END SPEC
{
  for i := x.r to x.r + k
    invariant forall a, b :: x.r <= a < i && x.c <= b < x.c + k ==> Free(occ, Cell(a, b))
  {
    for j := x.c to x.c + k
      invariant forall b :: x.c <= b < j ==> Free(occ, Cell(i, b))
    {
      if occ[i, j] {
        // WHY: the verifier needs the term Free(occ, Cell(i, j)) to refute FootFree's forall.
        assert !Free(occ, Cell(i, j));
        return false;
      }
    }
  }
  return true;
}

/* SKELETON · Inflate
  1. Allocate cf with occ.Length0 - k + 1 rows and occ.Length1 - k + 1 columns. It is fresh,
     so writing it never changes occ, nor FootFree(occ, …).                                 R3, W2
  2. Two nested loops over cf: rows r from 0 to cf.Length0, columns c from 0 to cf.Length1. R1, W2
  3. Invariants, in index form (the third postcondition with cf.Length0 replaced by r):
       outer: every row before r is right:
         forall a, b :: 0 <= a < r && 0 <= b < cf.Length1 ==> (cf[a, b] <==> …)             R1, W2
       inner: the outer invariant again (the inner loop writes cf, so without it the
       verifier forgets every cell), and the cells of row r before column c.                R4, W2
  4. In the body: ok := CheckFoot(occ, k, Cell(r, c)); then cf[r, c] := ok;. The call's
     requires holds with no step: r < cf.Length0 gives r + k <= occ.Length0. FootFree is ghost,
     so the code calls CheckFoot instead.
  5. After the loops, the outer invariant at r = cf.Length0 is the third postcondition.     R1
  Checkpoints. Without the restated outer invariant in the inner loop, or without the row-r
  invariant: "this invariant could not be proved to be maintained by the loop" on the outer
  loop's invariant. Without the outer loop's invariant: two errors, "a postcondition could not
  be proved on this return path" at the method body's opening `{` (related location the third
  postcondition) and "this loop invariant could not be proved on entry" on the restated
  invariant in the inner loop. Writing cf[r, c] := FootFree(occ, k, Cell(r, c)); is rejected
  before verification: "a call to a ghost predicate is allowed only in specification contexts".
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
method Inflate(occ: array2<bool>, k: nat) returns (cf: array2<bool>)
  requires 1 <= k <= occ.Length0 && k <= occ.Length1
  ensures fresh(cf)
  ensures cf.Length0 == occ.Length0 - k + 1 && cf.Length1 == occ.Length1 - k + 1
  ensures forall r, c :: 0 <= r < cf.Length0 && 0 <= c < cf.Length1 ==>
            (cf[r, c] <==> FootFree(occ, k, Cell(r, c)))
// END SPEC
{
  cf := new bool[occ.Length0 - k + 1, occ.Length1 - k + 1];
  for r := 0 to cf.Length0
    invariant forall a, b :: 0 <= a < r && 0 <= b < cf.Length1 ==> (cf[a, b] <==> FootFree(occ, k, Cell(a, b)))
  {
    for c := 0 to cf.Length1
      // WHY: the inner loop writes cf, so it must restate what the outer loop knows about cf.
      invariant forall a, b :: 0 <= a < r && 0 <= b < cf.Length1 ==> (cf[a, b] <==> FootFree(occ, k, Cell(a, b)))
      invariant forall b :: 0 <= b < c ==> (cf[r, b] <==> FootFree(occ, k, Cell(r, b)))
    {
      var ok := CheckFoot(occ, k, Cell(r, c));
      cf[r, c] := ok;
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two scans of a rectangle. CheckFoot is W1 with the loop bounds moved onto the footprint;
    Inflate is W2 with each entry computed by a call to CheckFoot (W1, W2).
H2. Each loop pair has two invariants in index form: the rows already done, and the current row
    up to the column (R1). At `return false` name the occupied cell (R2). In Inflate the inner
    loop writes cf, so it restates the outer invariant (R4).
H3. CheckFoot: invariant forall a, b :: x.r <= a < i && x.c <= b < x.c + k ==> Free(occ, Cell(a, b))
               invariant forall b :: x.c <= b < j ==> Free(occ, Cell(i, b))
               body: if occ[i, j] { assert !Free(occ, Cell(i, j)); return false; }
    Inflate:   the inner loop has the outer invariant
               forall a, b :: 0 <= a < r && 0 <= b < cf.Length1 ==> (cf[a, b] <==> FootFree(occ, k, Cell(a, b)))
               plus forall b :: 0 <= b < c ==> (cf[r, b] <==> FootFree(occ, k, Cell(r, b)))
*/
