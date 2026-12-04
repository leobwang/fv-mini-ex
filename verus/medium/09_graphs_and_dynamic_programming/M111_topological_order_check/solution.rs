// M111 | Check a topological order | 15-20 min | adjacency lists, position array, <==> with counterexamples, exists witnesses, loop_isolation(false), nested loops
// GOAL
//   g is a directed graph as adjacency lists: the vertices are 0..n-1 with n = g.len(), and row
//   g[u] lists u's out-neighbours (repeats and self-loops allowed). g.deep_view() is g as a
//   Seq<Seq<usize>>; wf(g.deep_view()) says every entry of every row is a vertex, and
//   edge(g, u, v) says u -> v is an edge. ord is a candidate order of the vertices.
//   is_topo(g, ord) says: every ord[i] is a vertex, no vertex appears twice (no_duplicates),
//   every vertex appears (ord.contains(v)), and every edge ord[i] -> ord[j] goes forward (i < j).
//   Return r with r <==> is_topo(g.deep_view(), ord@). (A self-loop u -> u makes every order fail.)
//
// GUIDE
//   Entries R1–R5 and W1–W2: one per construct or combination, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.
//   To try a checkpoint, edit problem.rs in place and restore it.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn wf(g: Seq<Seq<usize>>) -> bool {
    forall|u: int, k: int| 0 <= u < g.len() && 0 <= k < g[u].len() ==> #[trigger] g[u][k] < g.len()
}

spec fn edge(g: Seq<Seq<usize>>, u: int, v: int) -> bool {
    0 <= u < g.len() && 0 <= v < g.len() && g[u].contains(v as usize)
}

spec fn is_topo(g: Seq<Seq<usize>>, ord: Seq<usize>) -> bool {
    &&& forall|i: int| 0 <= i < ord.len() ==> #[trigger] ord[i] < g.len()
    &&& ord.no_duplicates()
    &&& forall|v: usize| v < g.len() ==> #[trigger] ord.contains(v)
    &&& forall|i: int, j: int| 0 <= i < ord.len() && 0 <= j < ord.len() && #[trigger] edge(g, ord[i] as int, ord[j] as int) ==> i < j
}
// END SPEC

/* SKELETON · is_topological_order
  1. Put #[verifier::loop_isolation(false)] above `fn is_topological_order` (outside the spec
     region). Only the first loop changes anything (pos); the edge loops only read, so they see
     the `requires`, pos's facts and the outer loop's invariant with nothing restated.        R1
  2. A position array: n = g.len(), m = ord.len(), pos = vec![m; n]; m means "not placed yet"
     (every position is < m). One loop for i in 0..m with v = ord[i]: return false if v >= n
     (out of range) or if pos[v] != m (a duplicate); otherwise pos.set(v, i). Invariants:     R2
       pos.len() == n
       every entry placed so far is a vertex and is found:  forall|j: int| 0 <= j < i ==> …
       every slot is empty or right:  forall|x: int| 0 <= x < n ==> pos[x] == m || (…)
     (Neither `return false` here needs a witness: the reads ord[i] and pos[v] supply it.)
  3. The edge loops: for u in 0..n, and inside it for i in 0..g[u].len() with v = g[u][i].
       pos[u] == m: u is missing. Assert the counterexample !ord@.contains(u); return false. R3
       Right after reading v, bridge the read to wf (so pos[v] is in bounds) and to edge.    R4
       pos[v] <= pos[u]: a backward edge. Assert edge(…) at ord's entries at positions pos[u]
       and pos[v] (they are u and v); return false.                                          R3
  4. Invariants of the edge loops, W1's shape. Outer: every vertex before u is placed
     (pos[x] < m), and every edge out of it goes forward: pos[x] < pos[g[x][k]] (trigger
     g[x][k]). Inner: the first i entries of row u go forward.                                W1
  5. After the loops, return true. Coverage needs a position for each vertex x: an
     assert forall|x: usize| x < n implies ord@.contains(x) by { … }. The other three
     clauses of is_topo then follow by themselves.                                            R5
  Checkpoints. Without step 1 (6 errors; isolated loops forget m == ord.len(), pos.len() == n and
  the `requires`): "precondition not satisfied" at `ord[i]`, `pos[u]` and `g[u][i]`;
  "postcondition not satisfied" at the out-of-range `return false`; and "assertion failed" at the
  missing-vertex assert and at the R4 bridge. Without pos.len() == n: "precondition not satisfied"
  at `pos[v]` and `pos[u]`. Without the every-slot invariant: "postcondition not satisfied" at the
  duplicate's `return false`, and the R5 witness gets "assertion failed". Without the R3 assert on
  a missing vertex, or the one on a backward edge: "postcondition not satisfied" on r <==>
  is_topo(…), at that `return false`. Without the R4 bridge: "precondition not satisfied" at
  `pos[v]`, and the backward-edge assert gets "assertion failed". Without the inner invariant:
  "invariant not satisfied at end of loop body" on the outer forward-edges invariant; without that
  one: "postcondition not satisfied" at `true`. Without the R5 witness: "assertion failed" on the
  assert forall.
*/
#[verifier::loop_isolation(false)]
// BEGIN SPEC
fn is_topological_order(g: &Vec<Vec<usize>>, ord: &Vec<usize>) -> (r: bool)
    requires
        wf(g.deep_view()),
    ensures
        r <==> is_topo(g.deep_view(), ord@),
// END SPEC
{
    let n = g.len();
    let m = ord.len();
    // WHY: m = ord.len() as "not placed yet": every real position is < m, so it can't collide.
    let mut pos: Vec<usize> = vec![m; n];
    for i in 0..m
        invariant
            pos.len() == n,
            forall|j: int| 0 <= j < i ==> #[trigger] ord[j] < n && pos[ord[j] as int] == j,
            forall|x: int| 0 <= x < n ==> #[trigger] pos[x] == m || (pos[x] < i && ord[pos[x] as int] == x),
    {
        let v = ord[i];
        if v >= n {
            return false;
        }
        if pos[v] != m {
            return false;
        }
        pos.set(v, i);
    }
    for u in 0..n
        invariant
            forall|x: int| 0 <= x < u ==> #[trigger] pos[x] < m,
            forall|x: int, k: int| 0 <= x < u && 0 <= k < g[x].len() ==> pos[x] < pos[#[trigger] g[x][k] as int],
    {
        if pos[u] == m {
            // WHY: the counterexample to coverage; it also puts the trigger term contains(u) in the context.
            assert(!ord@.contains(u));
            return false;
        }
        for i in 0..g[u].len()
            invariant
                forall|k: int| 0 <= k < i ==> pos[u as int] < pos[#[trigger] g[u as int][k] as int],
        {
            let v = g[u][i];
            // WHY: the exec read does not fire wf(g.deep_view()); this deep_view term does.
            assert(g.deep_view()[u as int][i as int] == v);
            if pos[v] <= pos[u] {
                // WHY: the counterexample: edge at positions pos[u] >= pos[v].
                assert(edge(g.deep_view(), ord@[pos[u as int] as int] as int, ord@[pos[v as int] as int] as int));
                return false;
            }
        }
    }
    // WHY: contains(x) is an exists over positions; pos[x] is the witness.
    assert forall|x: usize| x < n implies ord@.contains(x) by {
        assert(ord@[pos[x as int] as int] == x);
    }
    true
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three loops. The first fills pos (pos[v] = the position of v in ord), and catches entries out
    of range and duplicates (R2). The other two walk every edge u -> v and compare pos[u] with
    pos[v], like W1; they also catch a vertex that never got a position (W2). Turn loop isolation
    off (R1) so only the first loop needs a long invariant.
H2. Every `return false` must show is_topo fails. Out-of-range and duplicates are found by the
    verifier; a missing vertex needs assert(!ord@.contains(u)) and a backward edge needs
    assert(edge(…)) at the two positions (R3), after the deep_view bridge of g[u][i] (R4).
    `return true` needs coverage: an assert forall with the witness position pos[x] (R5).
H3. first loop: invariant pos.len() == n,
        forall|j: int| 0 <= j < i ==> #[trigger] ord[j] < n && pos[ord[j] as int] == j,
        forall|x: int| 0 <= x < n ==> #[trigger] pos[x] == m || (pos[x] < i && ord[pos[x] as int] == x),
    outer: invariant forall|x: int| 0 <= x < u ==> #[trigger] pos[x] < m,
        forall|x: int, k: int| 0 <= x < u && 0 <= k < g[x].len() ==> pos[x] < pos[#[trigger] g[x][k] as int],
    inner: invariant forall|k: int| 0 <= k < i ==> pos[u as int] < pos[#[trigger] g[u as int][k] as int],
    asserts: assert(!ord@.contains(u));   assert(g.deep_view()[u as int][i as int] == v);
        assert(edge(g.deep_view(), ord@[pos[u as int] as int] as int, ord@[pos[v as int] as int] as int));
        assert forall|x: usize| x < n implies ord@.contains(x) by { assert(ord@[pos[x as int] as int] == x); }
*/
