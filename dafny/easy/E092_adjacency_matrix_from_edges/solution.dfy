// E092 | Adjacency matrix from an edge set | 1-2 min | nested seq comprehension, sequence membership, adjacency list
// GOAL
//   A directed graph g has the vertices 0..n-1, n = |g|, and gives its edge set as adjacency
//   lists: g[u] lists the successors of u, so (u, v) is an edge exactly when v in g[u]
//   (ValidGraph: every listed successor is a vertex). Return its adjacency matrix M: n rows of n
//   booleans each (SquareB), with M[u][v] true exactly when (u, v) is an edge. One expression.
//
// GUIDE
//   Entries R1–R3 (one per construct) and W1 (a combination): each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · AdjMatrix
  1. The matrix is a sequence of n rows, each a sequence of n booleans: a seq comprehension
     whose element is another seq comprehension, seq(n, u => seq(n, v => …)).                R1
  2. Entry v of row u says whether v is listed in g[u]: a sequence membership test.           R3
  3. The outer lambda reads g[u], so it needs the bounds on u as a `requires`. The inner
     lambda sees that requires and needs none of its own: it never indexes with v.           R2, W1
  Checkpoints. The stub []: one error, "a postcondition could not be proved on this return
  path", on |M| == |g|. Without the outer requires: "index out of range" on g[u]. Rows of
  length |g[u]| (the number of successors of u) instead of |g|: the postcondition error, on
  SquareB(M). Rows and columns swapped, seq(n, v => seq(n, u requires … => v in g[u])): the
  postcondition error, on the ensures about M[u][v].
*/

// BEGIN SPEC
ghost predicate ValidGraph(g: seq<seq<nat>>) {
  forall u, i :: 0 <= u < |g| && 0 <= i < |g[u]| ==> g[u][i] < |g|
}

ghost predicate SquareB(M: seq<seq<bool>>) {
  forall u :: 0 <= u < |M| ==> |M[u]| == |M|
}

function AdjMatrix(g: seq<seq<nat>>): (M: seq<seq<bool>>)
  requires ValidGraph(g)
  ensures |M| == |g| && SquareB(M)
  ensures forall u, v :: 0 <= u < |g| && 0 <= v < |g| ==> (M[u][v] <==> v in g[u])
// END SPEC
{
  seq(|g|, u requires 0 <= u < |g| => seq(|g|, v => v in g[u]))
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A matrix here is a sequence of rows. One seq comprehension builds a row; another builds the
    sequence of rows, with the row comprehension as its element (R1).
H2. seq(n, u => seq(n, v => …)) whose entry is a membership test on g[u] (R3). The outer lambda
    indexes g, so give it a requires, as W1 does; the inner one needs none (R2).
H3. seq(|g|, u requires 0 <= u < |g| => seq(|g|, v => …))
*/
