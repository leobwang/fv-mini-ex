// M070 | Shortest-path certificate | 10-15 min | walk induction, lemma out-parameter, assign such that, decreases, certificates
// GOAL
//   A digraph on the vertices 0..n-1, n = |g|, is an adjacency list g: g[u] lists the targets of
//   u's edges, and ValidGraph(g) says every target is < n. A walk p is a nonempty sequence of
//   vertices, each a successor of the one before (IsWalk); it has |p| - 1 edges, and
//   WalkFromTo(g, p, s, t) says it runs from s to t. A BFS from the source s outputs a table
//   dist: dist[v] >= 0 claims that the fewest edges on a walk from s to v is dist[v], and
//   dist[v] < 0 claims v is unreachable. Check such a table with two local conditions:
//   Triangle (along every edge u -> v with dist[u] >= 0, 0 <= dist[v] <= dist[u] + 1) and Tight
//   (every v != s with dist[v] >= 0 has a parent: HasParent, an edge u -> v with
//   0 <= dist[u] == dist[v] - 1). Prove that they certify the table: LowerBound (Triangle =>
//   every walk from s ends at a vertex t with 0 <= dist[t] <= its number of edges) and Witness
//   (Tight => for every v with dist[v] >= 0, build a walk from s to v with exactly dist[v]
//   edges). Both lemmas carry {:induction false}, the topic's rule for frozen lemmas; automatic
//   induction would not prove them either, so the recursive calls are yours.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · LowerBound
  1. Induction on the walk by dropping its LAST vertex, as in E093: split on |p| > 1. The base
     case |p| == 1 is the walk [s], with 0 edges and dist[s] == 0: nothing to write.         R1
  2. |p| > 1: call LowerBound on the prefix p[..|p| - 1]. It is again a walk from s (a
     `forall`-defined IsWalk carries over to a slice by itself), and the call gives
     0 <= dist[p[|p| - 2]] <= |p| - 2.                                                       R1
  3. The last edge p[|p| - 2] -> p[|p| - 1] starts at a labelled vertex, so Triangle gives
     0 <= dist[p[|p| - 1]] <= dist[p[|p| - 2]] + 1 <= |p| - 1. The verifier makes this one
     step by itself (W1).                                                                     W1
  Checkpoints. Empty body: two errors "a postcondition could not be proved on this return
  path", one on each comparison of the ensures (0 <= dist[…] and … <= |p| - 1). The call
  outside the `if`: "a precondition for this call could not be proved", pointing at IsWalk's
  |p| >= 1. The call on p instead of the prefix: "decreases clause might not decrease".
*/

// BEGIN SPEC
ghost predicate ValidGraph(g: seq<seq<nat>>) {
  forall u, i :: 0 <= u < |g| && 0 <= i < |g[u]| ==> g[u][i] < |g|
}

ghost predicate IsWalk(g: seq<seq<nat>>, p: seq<nat>) {
  |p| >= 1 && (forall i :: 0 <= i < |p| ==> p[i] < |g|) &&
  (forall i :: 0 <= i < |p| - 1 ==> p[i + 1] in g[p[i]])
}

ghost predicate WalkFromTo(g: seq<seq<nat>>, p: seq<nat>, s: nat, t: nat) {
  IsWalk(g, p) && p[0] == s && p[|p| - 1] == t
}

ghost predicate Triangle(g: seq<seq<nat>>, dist: seq<int>)
  requires ValidGraph(g) && |dist| == |g|
{
  forall u, v :: 0 <= u < |g| && v in g[u] && dist[u] >= 0 ==> 0 <= dist[v] <= dist[u] + 1
}

lemma {:induction false} LowerBound(g: seq<seq<nat>>, dist: seq<int>, s: nat, p: seq<nat>)
  requires ValidGraph(g) && |dist| == |g| && s < |g| && dist[s] == 0
  requires Triangle(g, dist)
  requires IsWalk(g, p) && p[0] == s
  ensures 0 <= dist[p[|p| - 1]] <= |p| - 1
  decreases |p|
// END SPEC
{
  if |p| > 1 {
    LowerBound(g, dist, s, p[..|p| - 1]);
  }
}

/* SKELETON · Witness
  1. A lemma with an out-parameter: you build the walk p and assign it, as in a method. Build it
     BACKWARDS from v, one parent at a time, by recursion. Split on v == s.                  R2
  2. v == s: the walk [s] has 0 edges, and dist[s] == 0.
  3. v != s: v is labelled and not s, so Tight at v gives HasParent(g, dist, v). Name the
     parent u with `:|`, using HasParent's body as the condition (keep 0 <= u < |g|).        R3
  4. Call Witness on u. The frozen measure is dist[v]: dist[u] == dist[v] - 1 is smaller, and
     dist[v] >= 0 is in the requires, so the call is allowed. It returns q, a walk from s to u
     with dist[u] edges.                                                                     R2
  5. Append v: p := q + [v]. The new last edge u -> v is the parent's edge, so IsWalk of the
     longer walk follows by itself, and the edge count goes up by one.                   R4, W2
  Checkpoints. Empty body: five errors "a postcondition could not be proved on this return
  path": four inside WalkFromTo (IsWalk's |p| >= 1 and its vertex bound, p[0] == s, the last
  vertex) and one on |p| - 1 == dist[v]. The `:|` without the v == s split: "cannot establish
  the existence of LHS values that satisfy the such-that predicate". The call on v instead of
  u: "decreases clause might not decrease". [v] + q instead of q + [v]: two postcondition
  errors, on IsWalk's edge clause and on p[0] == s.
*/

// BEGIN SPEC
ghost predicate HasParent(g: seq<seq<nat>>, dist: seq<int>, v: nat)
  requires |dist| == |g| && v < |g|
{
  exists u :: 0 <= u < |g| && v in g[u] && 0 <= dist[u] == dist[v] - 1
}

ghost predicate Tight(g: seq<seq<nat>>, dist: seq<int>, s: nat)
  requires |dist| == |g|
{
  forall v :: 0 <= v < |g| && v != s && dist[v] >= 0 ==> HasParent(g, dist, v)
}

lemma {:induction false} Witness(g: seq<seq<nat>>, dist: seq<int>, s: nat, v: nat) returns (p: seq<nat>)
  requires ValidGraph(g) && |dist| == |g| && s < |g| && dist[s] == 0
  requires Tight(g, dist, s)
  requires v < |g| && dist[v] >= 0
  ensures WalkFromTo(g, p, s, v) && |p| - 1 == dist[v]
  decreases dist[v]
// END SPEC
{
  if v == s {
    p := [s];
  } else {
    // WHY: the exists comes from Tight at v, whose guard v != s holds only in this branch.
    var u :| 0 <= u < |g| && v in g[u] && 0 <= dist[u] == dist[v] - 1;
    // WHY: dist[u] == dist[v] - 1 lowers the frozen measure dist[v].
    var q := Witness(g, dist, s, u);
    p := q + [v];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. LowerBound is E093's walk induction with a number instead of a set: the induction hypothesis
    bounds the label of the vertex before the last, and Triangle adds at most 1 (R1, W1).
    Witness builds the walk backwards from v, one parent at a time (W2).
H2. LowerBound: if |p| > 1, call it on the prefix p[..|p| - 1]. Witness: if v == s, return [s];
    otherwise pick the parent u with `:|` (R3), call Witness on u (R2), and append v (R4).
H3. LowerBound:  if |p| > 1 { LowerBound(g, dist, s, p[..|p| - 1]); }
    Witness, else branch:  var u :| 0 <= u < |g| && v in g[u] && 0 <= dist[u] == dist[v] - 1;
                           var q := Witness(g, dist, s, u);  p := q + [v];
*/
