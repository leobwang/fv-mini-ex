// E104 | Neighbour lookup in adjacency lists | 1-2 min | nested Vec views, deep_view, trigger bridge assert, contains witness
// GOAL
//   A graph on the vertices 0..n-1 (n = g.len()) is a Vec of adjacency lists: g[u] lists the
//   neighbours of u, and g.deep_view() is the same lists as a Seq<Seq<usize>>. wf(g) says every
//   listed neighbour is a vertex (< n); edge(g, u, v) says u and v are vertices and v is in g[u].
//   mark holds one bool per vertex. Return the mark of v = g[u][k], the k-th neighbour of u, and
//   show that u -> v is an edge.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · neighbour_mark
  1. Read the neighbour: v = g[u][k]. The two index goals (u < g.len(), k < g[u].len()) come
     from the `requires`.                                                                      R1
  2. One bridge assert that mentions the entry of g.deep_view() at (u, k) and says it is v.
     The two views agree on it (R2), and naming that term is what fires wf's forall, so
     v < g.len() == mark.len() becomes known (R3). The same term is the witness for
     "g.deep_view()[u] contains v" inside edge (R4).                                     R2 R3 R4
  3. Return mark[v].
  Checkpoints. Without step 2: "precondition not satisfied" on mark[v] and "postcondition not
  satisfied" on the edge clause. The same two errors if the assert names g[u as int][k as int]
  (the plain view) instead of the deep_view entry.
*/
// BEGIN SPEC
spec fn wf(g: Seq<Seq<usize>>) -> bool {
    forall|u: int, k: int| 0 <= u < g.len() && 0 <= k < g[u].len() ==> #[trigger] g[u][k] < g.len()
}

spec fn edge(g: Seq<Seq<usize>>, u: int, v: int) -> bool {
    0 <= u < g.len() && 0 <= v < g.len() && g[u].contains(v as usize)
}

fn neighbour_mark(g: &Vec<Vec<usize>>, mark: &Vec<bool>, u: usize, k: usize) -> (r: bool)
    requires
        wf(g.deep_view()),
        mark.len() == g.len(),
        u < g.len(),
        k < g[u as int].len(),
    ensures
        r == mark[g[u as int][k as int] as int],
        edge(g.deep_view(), u as int, g[u as int][k as int] as int),
// END SPEC
{
    let v = g[u][k];
    assert(g.deep_view()[u as int][k as int] == v);
    mark[v]
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Read v = g[u][k] (R1). The verifier knows v == g[u][k] but cannot yet index mark with it:
    wf talks about g.deep_view(), not about g[u][k] (R3).
H2. wf's forall fires only on a term g.deep_view()[u][k]. Write one assert that names that term
    (R2: it equals v); it also supplies the witness for the `contains` inside edge (R4).
H3. let v = g[u][k]; assert(g.deep_view()[u as int][k as int] == v); mark[v]
*/
