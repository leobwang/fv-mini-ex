// M265 | Manhattan heuristic is admissible on a 4-grid | 6-10 min | datatype Cell, function-typed parameter, {:induction false}, induction on p[1..], lemma call, exists witness, A* heuristic, robotics
// GOAL
//   A* search on a grid is optimal when its heuristic is admissible: it never overestimates the
//   cost of reaching the goal. A cell is Cell(r, c) (row r, column c, any integers). Adj4(a, b):
//   b is one step from a along a grid axis (4-connectivity). Walk(p): p: seq<Cell> has at least
//   one cell and consecutive cells are Adj4. Entering cell z costs cost(z), a nat (cost is a
//   function-typed parameter, Cell -> nat), and every cell costs at least cmin: nat. Cost(cost, p)
//   is the cost of the walk p: the sum of cost(z) over the cells it enters, p[1] to p[|p| - 1]
//   (the start p[0] is free). Abs(x) is |x|, and H(x, g) = |x.r - g.r| + |x.c - g.c| is the
//   Manhattan distance from x to the goal g. The heuristic is cmin * H(x, g) (with cmin = 1, the
//   plain Manhattan heuristic). Consistent, already proved, is the one-step fact: one Adj4 move
//   a -> b lowers cmin * H(·, g) by at most cost(b). Prove Admissible: every walk p ending at g
//   costs at least cmin * H(p[0], g). Admissible carries {:induction false}, which turns off
//   Dafny's automatic induction on it: write the induction yourself. Then prove NotAdmissible8:
//   with diagonal moves allowed (8-connectivity, Adj8; Walk8 as Walk with Adj8) and every move
//   costing 1, so a walk costs |p| - 1, some walk p costs less than H(p[0], p[|p| - 1]): the
//   Manhattan heuristic is not admissible on an 8-grid.
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// A grid cell: row r, column c.
datatype Cell = Cell(r: int, c: int)

// 4-connectivity: b is one step from a along a grid axis.
predicate Adj4(a: Cell, b: Cell)
{
  (a.r == b.r && (b.c == a.c - 1 || b.c == a.c + 1)) ||
  (a.c == b.c && (b.r == a.r - 1 || b.r == a.r + 1))
}

// A 4-connected walk: at least one cell, and consecutive cells are Adj4.
ghost predicate Walk(p: seq<Cell>)
{
  |p| >= 1 && forall i :: 0 <= i < |p| - 1 ==> Adj4(p[i], p[i + 1])
}

// The absolute value |x|.
function Abs(x: int): nat
{
  if x < 0 then -x else x
}

// Manhattan distance from x to the goal g.
function H(x: Cell, g: Cell): nat
{
  Abs(x.r - g.r) + Abs(x.c - g.c)
}

// Cost of a walk: cost(z) summed over the cells it enters, p[1] .. p[|p| - 1].
function Cost(cost: Cell -> nat, p: seq<Cell>): nat
{
  if |p| <= 1 then 0 else cost(p[1]) + Cost(cost, p[1..])
}

// Consistency, already proved: one Adj4 move a -> b lowers cmin * H(., g) by at most cost(b).
lemma Consistent(cost: Cell -> nat, cmin: nat, a: Cell, b: Cell, g: Cell)
  requires forall z :: cost(z) >= cmin
  requires Adj4(a, b)
  ensures cmin * H(a, g) <= cost(b) + cmin * H(b, g)
{
  assert H(a, g) <= H(b, g) + 1;
  assert cmin * H(a, g) <= cmin * (H(b, g) + 1);
}
// END SPEC

/* SKELETON · Admissible
  1. Split on the length of the walk with `if |p| > 1 { … }`. The other case, |p| == 1, needs
     nothing: then p[0] == g, and H(g, g) == 0 == Cost(cost, p).                              R1
  2. In the branch, call Admissible on p[1..], the walk from p[1] to g: it is shorter, and the
     verifier sees by itself that it is a Walk ending at g. The call gives
     cmin * H(p[1], g) <= Cost(cost, p[1..]).                                             R1, W1
  3. Still in the branch, call Consistent at the first move (p[0], p[1]). Its requires
     Adj4(p[0], p[1]) is the forall of Walk(p) at i = 0. Cost(cost, p) unfolds by itself to
     cost(p[1]) + Cost(cost, p[1..]), and the two facts add up to the ensures.            R2, W1
  Checkpoints. The empty body (the stub): "a postcondition could not be proved on this return
  path", related location the ensures. Steps 1 and 3 without the recursive call of step 2: the
  same error, at the `if` line. Steps 1 and 2 without the Consistent call of step 3:
  "Verification out of resource (Admissible)" at the lemma's name: the verifier searched for
  the multiplication step and gave up. Consistent at (p[1], p[0]) instead: the same. The two
  calls without the `if` around them: "a precondition for this call could not be proved" at
  the recursive call, related locations requires Walk(p) and |p| >= 1 in Walk.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} Admissible(cost: Cell -> nat, cmin: nat, p: seq<Cell>, g: Cell)
  requires forall z :: cost(z) >= cmin
  requires Walk(p) && p[|p| - 1] == g
  ensures cmin * H(p[0], g) <= Cost(cost, p)
// END SPEC
{
  if |p| > 1 {
    Admissible(cost, cmin, p[1..], g);
    // WHY: the verifier does not find the multiplication step by itself (out of resource).
    Consistent(cost, cmin, p[0], p[1], g);
  }
}

/* SKELETON · NotAdmissible8
  1. Choose a witness walk: a short 8-connected walk whose Manhattan distance from start to end
     is larger than its number of moves. A diagonal move does that.                          R3
  2. Assert Walk8 at your witness, written as a sequence literal. Dafny then evaluates the
     rest of the exists body on that literal by itself.                                       R3
  Checkpoints. The empty body (the stub): "a postcondition could not be proved on this return
  path", related location the ensures. A witness that is a walk but not a short cut, such as
  [Cell(0, 0), Cell(1, 0)]: the same error. A witness that is not a walk, such as
  [Cell(0, 0), Cell(2, 0)]: "assertion might not hold" at the assert, related location the
  forall of Walk8.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
// 8-connectivity: b is one of the eight cells around a (diagonal steps allowed).
predicate Adj8(a: Cell, b: Cell)
{
  a != b && -1 <= a.r - b.r <= 1 && -1 <= a.c - b.c <= 1
}

// An 8-connected walk: at least one cell, and consecutive cells are Adj8.
ghost predicate Walk8(p: seq<Cell>)
{
  |p| >= 1 && forall i :: 0 <= i < |p| - 1 ==> Adj8(p[i], p[i + 1])
}

// With unit move costs a walk p costs |p| - 1, and some 8-connected walk costs less than H.
lemma NotAdmissible8()
  ensures exists p :: Walk8(p) && H(p[0], p[|p| - 1]) > |p| - 1
// END SPEC
{
  assert Walk8([Cell(0, 0), Cell(1, 1)]);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Admissible is an induction on the walk, as W1 is on a route: the walk from p[1] on is a
    shorter walk to g (R1). NotAdmissible8 is an exists, so it needs a witness (R3).
H2. In the branch |p| > 1, two calls, as in W1: Admissible on p[1..] (R1), and Consistent at
    the first move (R2); the second supplies the multiplication step. For NotAdmissible8, one
    diagonal move has Manhattan length 2 and costs 1.
H3. In Admissible, after the recursive call: Consistent(cost, cmin, p[0], p[1], g);
    The witness for NotAdmissible8 is a sequence literal of two cells, inside assert Walk8(…);
*/
