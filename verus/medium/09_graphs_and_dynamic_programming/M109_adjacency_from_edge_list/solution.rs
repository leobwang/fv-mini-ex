// M109 | Adjacency lists from an edge list | 10-15 min | adjacency lists, nested push, deep_view, recursive filter spec, per-row invariant
// GOAL
//   A directed graph on the vertices 0..n-1 comes as an edge list: edges[i] = (u, v) is an edge
//   u -> v (repeats and self-loops allowed). Build its adjacency lists g: g.len() == n, and row
//   g[u] lists the target v of every edge (u, v), in edge-list order and with repeats; this is
//   targets(edges@, u). g.deep_view() is g as a Seq<Seq<usize>>, and wf(g.deep_view()) says every
//   entry of every row is a vertex (< g.len()).
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · build_adjacency
  1. n empty rows: a new Vec and a loop for i in 0..n that pushes Vec::new().                 R1
     Its invariant: g.len() == i, and every row so far is empty: forall|x: int| 0 <= x < i …  R1
  2. One loop over the edges: for i in 0..edges.len(). The body reads (u, v) = edges[i] and
     appends v to row u with g[u].push(v): only row u changes.                                R3
  3. Invariants of the edge loop:
       the `requires` on edges, restated                 loop isolation                        R2
       g.len() == n                                      rows are never added or removed       R3
       every row is right for the edges scanned so far:
         forall|x: int| 0 <= x < n ==> g[x]@ == …        (a W1 invariant, one per row)         W1
       every entry is a vertex: forall|x: int, k: int| … ==> g[x][k] < n                       R5
  4. In the body, before the push: unfold targets one edge (R4).                              R4
  5. After the loop: the scanned prefix is all of edges@ (W1's last step). wf(g.deep_view())
     then follows from the R5 invariant by itself.                                            R5
  Checkpoints. Without the R4 step: "invariant not satisfied at end of loop body" on the rows
  invariant. Without the restated `requires`: "precondition not satisfied" at g[u].push(v), and
  the entries invariant is "not satisfied at end of loop body". Without the R5 invariant:
  "postcondition not satisfied" on wf(g.deep_view()). Without the empty-rows invariant of step 1:
  "invariant not satisfied before loop" on the edge loop's rows and entries invariants. Without
  the last =~= of step 5: "postcondition not satisfied" on the rows clause.
*/
// BEGIN SPEC
spec fn wf(g: Seq<Seq<usize>>) -> bool {
    forall|u: int, k: int| 0 <= u < g.len() && 0 <= k < g[u].len() ==> #[trigger] g[u][k] < g.len()
}

spec fn targets(es: Seq<(usize, usize)>, u: int) -> Seq<usize>
    decreases es.len(),
{
    if es.len() == 0 {
        seq![]
    } else if es.last().0 == u {
        targets(es.drop_last(), u).push(es.last().1)
    } else {
        targets(es.drop_last(), u)
    }
}

fn build_adjacency(n: usize, edges: &Vec<(usize, usize)>) -> (g: Vec<Vec<usize>>)
    requires
        forall|i: int| 0 <= i < edges.len() ==> #[trigger] edges[i].0 < n && edges[i].1 < n,
    ensures
        g.len() == n,
        wf(g.deep_view()),
        forall|u: int| 0 <= u < n ==> #[trigger] g[u]@ == targets(edges@, u),
// END SPEC
{
    let mut g: Vec<Vec<usize>> = Vec::new();
    for i in 0..n
        invariant
            g.len() == i,
            forall|x: int| 0 <= x < i ==> #[trigger] g[x]@ == Seq::<usize>::empty(),
    {
        g.push(Vec::new());
    }
    for i in 0..edges.len()
        invariant
            forall|j: int| 0 <= j < edges.len() ==> #[trigger] edges[j].0 < n && edges[j].1 < n,
            g.len() == n,
            forall|x: int| 0 <= x < n ==> #[trigger] g[x]@ == targets(edges@.subrange(0, i as int), x),
            forall|x: int, k: int| 0 <= x < n && 0 <= k < g[x].len() ==> #[trigger] g[x][k] < n,
    {
        let (u, v) = edges[i];
        // WHY: targets peels the LAST edge; without this it does not unfold on the longer prefix.
        assert(edges@.subrange(0, i + 1).drop_last() =~= edges@.subrange(0, i as int));
        g[u].push(v);
    }
    assert(edges@.subrange(0, edges.len() as int) =~= edges@);
    g
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. First n empty rows (R1), then one pass over the edges that pushes each target onto its
    source's row (R3). Each row then grows exactly like W1's filtered Vec.
H2. Edge-loop invariants: the restated `requires` (R2); g.len() == n; every row equals targets of
    the prefix edges@.subrange(0, i) (W1, one per row); every entry < n (R5), which gives wf. In the
    body unfold targets with the drop_last =~= assert (R4); after the loop turn the prefix into
    edges@ with one more =~=.
H3. invariant forall|j: int| 0 <= j < edges.len() ==> #[trigger] edges[j].0 < n && edges[j].1 < n,
        g.len() == n,
        forall|x: int| 0 <= x < n ==> #[trigger] g[x]@ == targets(edges@.subrange(0, i as int), x),
        forall|x: int, k: int| 0 <= x < n && 0 <= k < g[x].len() ==> #[trigger] g[x][k] < n,
    body: assert(edges@.subrange(0, i + 1).drop_last() =~= edges@.subrange(0, i as int));
    after: assert(edges@.subrange(0, edges.len() as int) =~= edges@);
*/
