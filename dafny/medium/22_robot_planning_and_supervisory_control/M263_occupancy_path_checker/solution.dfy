// M263 | Occupancy-grid path checker | 6-10 min | array2, bounds guards, early return, first-index result, prefix invariants, ghost predicate with reads, robotics
// GOAL
//   A supervisor checks a planned path before the robot executes it. The map is an occupancy grid
//   occ: array2<bool> with occ.Length0 rows and occ.Length1 columns; occ[r, c] == true means cell
//   (r, c) is occupied. A cell is Cell(r, c) (row r, column c, any integers). Adj4(a, b): b is one
//   step from a along a grid axis (4-connectivity). Free(occ, x): x lies inside the grid and is not
//   occupied. The plan is p: seq<Cell>, the cells the robot will visit in order. Write SafePrefix,
//   which returns k, the length of the longest safe start of the plan: the first k cells are all
//   Free and each step between them is Adj4, and if k < |p| then position k breaks the plan (p[k]
//   is not Free, or k > 0 and p[k] is not Adj4 to p[k - 1]). The robot may execute p[..k]; the
//   planner repairs the plan from there. Free is ghost (specs, invariants and asserts may use it,
//   code may not), so the code tests occ itself; Adj4 is an ordinary predicate that code may call.
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · SafePrefix
  1. One loop: for i := 0 to |p|, with two invariants about the part before i. Each is a
     postcondition with k replaced by i:
       every cell before i is free:             forall j :: 0 <= j < i ==> Free(occ, p[j])   R2, W1
       every step inside p[..i] is adjacent:    forall j :: 0 <= j < i - 1 ==> …             R3
  2. In the body, with x := p[i]:
       return i if x is outside the grid, BEFORE reading occ[x.r, x.c];                      R1, W1
       return i if occ[x.r, x.c] (occupied);                                                 R2, W1
       return i if i > 0 and x is not Adj4 to p[i - 1] (the guard keeps p[i - 1] legal).     R3
     Each `return i` needs no proof step: the invariants give the safe start p[..i], and the
     test that just failed makes position i the one that breaks the plan.
  3. After the loop, return |p|: the invariants at i = |p| are the prefix postconditions.     R2
  Checkpoints. Without the outside-the-grid return: two errors at occ[x.r, x.c], "index 0 out
  of range" and "index 1 out of range". Without `i > 0 &&`: "index out of range" at p[i - 1].
  Without the Free invariant: "a postcondition could not be proved on this return path" at the
  outside-the-grid `return i`, related location the Free postcondition; without the Adj4
  invariant, the same error there for the Adj4 postcondition; without both, two such errors,
  both at `return |p|` (Dafny reports each failing postcondition once, at one return path).
  Without the occupied test: "this invariant could not be proved to be maintained by the loop"
  on the Free invariant; without the adjacency test, the same error on the Adj4 invariant.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
// A grid cell: row r, column c.
datatype Cell = Cell(r: int, c: int)

// 4-connectivity: b is one step from a along a grid axis.
predicate Adj4(a: Cell, b: Cell)
{
  (a.r == b.r && (b.c == a.c - 1 || b.c == a.c + 1)) ||
  (a.c == b.c && (b.r == a.r - 1 || b.r == a.r + 1))
}

// x lies inside the occupancy grid occ and is not occupied.
ghost predicate Free(occ: array2<bool>, x: Cell)
  reads occ
{
  0 <= x.r < occ.Length0 && 0 <= x.c < occ.Length1 && !occ[x.r, x.c]
}

method SafePrefix(occ: array2<bool>, p: seq<Cell>) returns (k: nat)
  ensures k <= |p|
  ensures forall i :: 0 <= i < k ==> Free(occ, p[i])
  ensures forall i :: 0 <= i < k - 1 ==> Adj4(p[i], p[i + 1])
  ensures k < |p| ==> !Free(occ, p[k]) || (0 < k && !Adj4(p[k - 1], p[k]))
// END SPEC
{
  for i := 0 to |p|
    invariant forall j :: 0 <= j < i ==> Free(occ, p[j])
    invariant forall j :: 0 <= j < i - 1 ==> Adj4(p[j], p[j + 1])
  {
    var x := p[i];
    // WHY: occ[x.r, x.c] needs both indices in range; Free cannot be called from code.
    if !(0 <= x.r < occ.Length0 && 0 <= x.c < occ.Length1) { return i; }
    if occ[x.r, x.c] { return i; }
    if i > 0 && !Adj4(p[i - 1], x) { return i; }
  }
  return |p|;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Free is ghost, so the code reads occ itself. Scan the plan once and return i at the first
    position that breaks it, as W1 does with its waypoints (R2, W1).
H2. Two invariants, one per prefix postcondition, each with k replaced by i (R2 for the cells,
    R3 for the steps). Each test that reads an index comes after the test that makes it legal:
    the grid bounds before occ[x.r, x.c], i > 0 before p[i - 1] (R1).
H3. invariant forall j :: 0 <= j < i ==> Free(occ, p[j])
    invariant forall j :: 0 <= j < i - 1 ==> Adj4(p[j], p[j + 1])
    (body: if !(0 <= x.r < occ.Length0 && 0 <= x.c < occ.Length1) { return i; } before
     if occ[x.r, x.c] { return i; })
*/
