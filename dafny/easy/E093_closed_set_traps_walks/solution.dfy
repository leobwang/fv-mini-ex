// E093 | A closed set traps every walk | 2-3 min | walk induction, {:induction false}, slices, closed sets
// GOAL
//   g is a directed graph given by adjacency lists: its vertices are 0 .. |g| - 1, and g[u] lists
//   the successors of u. A walk p is a nonempty sequence of vertices in which each vertex is a
//   successor of the one before it (IsWalk). A set of vertices S is closed (Closed(g, S)) when every
//   successor of a vertex in S is in S. Prove ClosedTraps: a walk that starts in a closed set ends
//   in it. ClosedTraps carries {:induction false}, which turns off Dafny's automatic induction (it
//   would not find this proof either), so the recursive call is yours to write.
//
// GUIDE
//   Entries R1–R3 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · ClosedTraps
  1. Induction on the walk by dropping its LAST vertex: split on |p| > 1. The base case
     |p| == 1 (the walk is the single vertex p[0], first and last) needs no step.              R1
  2. |p| > 1: the prefix p[..|p| - 1] is again a walk from p[0], one vertex shorter, and its
     last vertex is p[|p| - 2]. The verifier knows all of that by itself.                      R2
  3. The induction hypothesis: call ClosedTraps on that prefix. It gives p[|p| - 2] in S. The
     last edge p[|p| - 2] -> p[|p| - 1] and Closed then give p[|p| - 1] in S; the verifier
     chains that one step by itself.                                                          R1, R3, W1
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", on the ensures. The call outside the `if`: "a precondition for this call could not be
  proved", pointing at IsWalk's |p| >= 1 (the prefix of a one-vertex walk is empty). The call
  on p itself instead of the prefix: "decreases clause might not decrease".
*/

// BEGIN SPEC
ghost predicate IsWalk(g: seq<seq<nat>>, p: seq<nat>) {
  |p| >= 1 && (forall i :: 0 <= i < |p| ==> p[i] < |g|) &&
  (forall i :: 0 <= i < |p| - 1 ==> p[i + 1] in g[p[i]])
}

ghost predicate Closed(g: seq<seq<nat>>, S: set<nat>) {
  forall u, v :: u in S && 0 <= u < |g| && v in g[u] ==> v in S
}

lemma {:induction false} ClosedTraps(g: seq<seq<nat>>, S: set<nat>, p: seq<nat>)
  requires Closed(g, S) && IsWalk(g, p) && p[0] in S
  ensures p[|p| - 1] in S
  decreases |p|
// END SPEC
{
  if |p| > 1 {
    ClosedTraps(g, S, p[..|p| - 1]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Closed only talks about ONE edge; a walk has many. Induct on the walk (R1), dropping its last
    vertex, so the induction hypothesis lands on the vertex just before the last one.
H2. if |p| > 1: call the lemma on the prefix p[..|p| - 1]. Its requires hold by themselves (R2),
    and the last edge is one use of Closed (R3). Nothing in the else branch. W1 is the same shape
    on an edge set.
H3. if |p| > 1 { ClosedTraps(g, S, p[..|p| - 1]); }
*/
