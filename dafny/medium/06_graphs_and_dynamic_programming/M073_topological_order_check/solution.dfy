// M073 | Topological order check | 15-20 min | adjacency lists, inverse permutation, nested loops, early return, ghost function with such-that, strengthened induction
// GOAL
//   A digraph on the vertices 0..n-1, n = |g|, is an adjacency list g: g[u] lists the targets of
//   u's edges, so there is an edge u -> v when v in g[u]. ValidGraph(g): every listed target is
//   < n. An order is a list of vertices; IsPermutation(order, n) says it lists each vertex exactly
//   once (length n, entries < n, Distinct: no entry twice, and every v < n occurs). TopoOrder(g,
//   order): every edge goes strictly forward, i.e. for positions i <= j, order[i] is not a target
//   of order[j] (i == j rules out self-loops). CheckTopo returns ok exactly when TopoOrder holds.
//   A walk p (IsWalk) is a nonempty list of vertices, each a target of the one before; it is a
//   cycle when it has >= 2 vertices and ends where it starts. TopoNoCycle: if a topological order
//   exists, there is no cycle. It carries {:induction false}, which turns off Dafny's automatic
//   induction, so any induction is yours to write.
//   Two parts, about 10 min each: CheckTopo (Part 1 of the cheatsheet), then TopoNoCycle (Part 2).
//
// GUIDE
//   Entries R1–R6 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method and the lemma below each have a SKELETON: the order in which those entries are used.

/* SKELETON · CheckTopo
  1. The inverse of order: a fresh array pos of |g| nats with pos[order[k]] == k, filled by one
     loop over k. Invariant: pos inverts the part of order already scanned,
     forall l :: 0 <= l < k ==> pos[order[l]] == … . Writing pos[order[k]] keeps the earlier
     entries because order has no entry twice (Distinct).                                     R1
  2. Scan every edge: for u := 0 to |g|, then for i := 0 to |g[u]| with v := g[u][i]. An edge
     that does not go forward (pos[v] <= pos[u]) answers false at once: return false.         R3
  3. Invariants, in the shape of R3's "the part scanned so far passes": outer, every edge
     leaving a vertex x < u goes up in pos; inner, every edge in g[u][..i] goes up. The inner
     loop assigns nothing the outer facts mention (only v), so unlike M068 it restates
     nothing: R4's probe shows the outer invariant still known inside.                        R4
  4. The early return. The postcondition there is "not TopoOrder": the verifier needs the pair
     of positions (pos[v], pos[u]), and so needs order[pos[v]] == v and order[pos[u]] == u.
     Step 1 gives pos[order[l]] == l only; make it look up the index l where v occurs (and
     the one for u) with R2's assert.                                                         R2
  5. After both loops, return true: TopoOrder follows from the outer invariant and step 1's,
     with no step.                                                                            R3
  Checkpoints. Without the step-4 assert: one error, "a postcondition could not be proved on
  this return path", at return false (the related location is ok <==> TopoOrder(g, order)).
  Asserting only v in order (or only u in order) gives the same error. Without the step-1
  invariant: the same single error at return false (the final return fails too, but Dafny
  reports each ensures clause once). Without the inner invariant: "this invariant could not be
  proved to be maintained by the loop" on the outer one. Without the outer invariant: "a
  postcondition could not be proved on this return path" at return true.
*/

// BEGIN SPEC
ghost predicate ValidGraph(g: seq<seq<nat>>) {
  forall u, i :: 0 <= u < |g| && 0 <= i < |g[u]| ==> g[u][i] < |g|
}

ghost predicate Distinct(p: seq<nat>) {
  forall i, j :: 0 <= i < j < |p| ==> p[i] != p[j]
}

ghost predicate IsPermutation(order: seq<nat>, n: nat) {
  |order| == n && (forall k :: 0 <= k < n ==> order[k] < n) && Distinct(order) &&
  (forall v :: 0 <= v < n ==> v in order)
}

ghost predicate TopoOrder(g: seq<seq<nat>>, order: seq<nat>)
  requires forall k :: 0 <= k < |order| ==> order[k] < |g|
{
  forall i, j :: 0 <= i <= j < |order| ==> order[i] !in g[order[j]]
}

method CheckTopo(g: seq<seq<nat>>, order: seq<nat>) returns (ok: bool)
  requires ValidGraph(g) && IsPermutation(order, |g|)
  ensures ok <==> TopoOrder(g, order)
// END SPEC
{
  var pos := new nat[|g|];
  for k := 0 to |g|
    invariant forall l :: 0 <= l < k ==> pos[order[l]] == l  // WHY: kept because order is Distinct
  {
    pos[order[k]] := k;
  }
  for u := 0 to |g|
    invariant forall x, j :: 0 <= x < u && 0 <= j < |g[x]| ==> pos[x] < pos[g[x][j]]
  {
    for i := 0 to |g[u]|
      invariant forall j :: 0 <= j < i ==> pos[u] < pos[g[u][j]]
    {
      var v := g[u][i];
      if pos[v] <= pos[u] {
        assert v in order && u in order;  // WHY: gives indices l with order[l] == v (== u), so order[pos[v]] == v
        return false;
      }
    }
  }
  return true;
}

/* SKELETON · TopoNoCycle
  1. "First vertex != last vertex" is not inductive: the call on the prefix says p[0] differs
     from p[|p| - 2], which says nothing about p[|p| - 1]. Prove something stronger: the
     POSITION in order rises along the walk.                                                  R6
  2. Positions as a ghost function: Pos(order, v) picks an index k with order[k] == v, by
     `var k :| …; k`, under requires v in order (IsPermutation gives that for every vertex).   R5
  3. A helper lemma (yours, outside the spec): for a walk with >= 2 vertices,
     Pos(order, p[0]) < Pos(order, p[|p| - 1]). Induction as in E093: drop the last vertex,
     under if |p| > 2. The last edge u -> v rises by itself: TopoOrder at the positions
     (Pos(order, v), Pos(order, u)) rules out the other order.                                R6
  4. TopoNoCycle: one call of the helper. Equal vertices would have equal positions.      R5, W2
  Checkpoints. TopoNoCycle by recursion on itself (if |p| > 2, call it on p[..|p| - 1]):
  "a postcondition could not be proved on this return path" on its ensures. The helper with
  an empty body: the same error on the helper's ensures. The helper's call outside the `if`:
  "a precondition for this call could not be proved" (the prefix of a 2-vertex walk has 1).
*/

// BEGIN SPEC
ghost predicate IsWalk(g: seq<seq<nat>>, p: seq<nat>) {
  |p| >= 1 && (forall i :: 0 <= i < |p| ==> p[i] < |g|) &&
  (forall i :: 0 <= i < |p| - 1 ==> p[i + 1] in g[p[i]])
}

lemma {:induction false} TopoNoCycle(g: seq<seq<nat>>, order: seq<nat>, p: seq<nat>)
  requires IsPermutation(order, |g|) && TopoOrder(g, order) && IsWalk(g, p) && |p| >= 2
  ensures p[0] != p[|p| - 1]
  decreases |p|
// END SPEC
{
  // WHY: p[0] != p[|p| - 1] is not inductive (the prefix call cannot reach the last vertex);
  // "the position rises" is, so Rises proves it by induction and one call finishes.
  Rises(g, order, p);
}

ghost function Pos(order: seq<nat>, v: nat): nat
  requires v in order
{
  var k :| 0 <= k < |order| && order[k] == v; k
}

lemma {:induction false} Rises(g: seq<seq<nat>>, order: seq<nat>, p: seq<nat>)
  requires IsPermutation(order, |g|) && TopoOrder(g, order) && IsWalk(g, p) && |p| >= 2
  ensures Pos(order, p[0]) < Pos(order, p[|p| - 1])
  decreases |p|
{
  if |p| > 2 { Rises(g, order, p[..|p| - 1]); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. CheckTopo: invert order into an array pos (R1), then test every edge u -> v for
    pos[u] < pos[v] (R3, R4). TopoNoCycle: a cycle would need a position that rises and comes
    back; prove "position rises" first (R6), with positions from a ghost function (R5).
H2. Invariants: pos[order[l]] == l for l < k; every edge out of x < u rises; every edge in
    g[u][..i] rises. Before return false, R2's assert for both ends of the edge. Lemma: a ghost
    function Pos with `:|`, a helper proved by recursion on the prefix (W2's shape).
H3. invariant forall l :: 0 <= l < k ==> pos[order[l]] == l
    invariant forall x, j :: 0 <= x < u && 0 <= j < |g[x]| ==> pos[x] < pos[g[x][j]]
    invariant forall j :: 0 <= j < i ==> pos[u] < pos[g[u][j]]
    if pos[v] <= pos[u] { assert v in order && u in order; return false; }
    ghost function Pos(order: seq<nat>, v: nat): nat requires v in order
      { var k :| 0 <= k < |order| && order[k] == v; k }
    helper: ensures Pos(order, p[0]) < Pos(order, p[|p| - 1]), body if |p| > 2 { call on p[..|p| - 1] }
*/
