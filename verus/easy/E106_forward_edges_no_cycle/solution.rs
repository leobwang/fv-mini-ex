// E106 | Forward edges never return | 2-3 min | induction on drop_last, decreases on a length, trigger on a spec fn call, graph walks
// GOAL
//   A graph g on the vertices 0 .. g.len() - 1 is a list of adjacency lists: g[u] lists the
//   targets of u's edges, so edge(g, u, v) means v occurs in g[u]. A walk p is a sequence of
//   vertices with an edge from each one to the next (is_walk); it has p.len() - 1 edges.
//   forward(g) says every edge goes from a smaller vertex to a larger one. Prove that a walk with
//   at least one edge ends at a larger vertex than it starts: p[0] < p.last(). So a forward
//   graph has no cycle. The measure `decreases p.len()` is part of the frozen signature.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn edge(g: Seq<Seq<usize>>, u: int, v: int) -> bool {
    0 <= u < g.len() && 0 <= v < g.len() && g[u].contains(v as usize)
}

spec fn is_walk(g: Seq<Seq<usize>>, p: Seq<int>) -> bool {
    &&& p.len() >= 1
    &&& forall|i: int| 0 <= i < p.len() ==> 0 <= #[trigger] p[i] < g.len()
    &&& forall|i: int| 0 <= i < p.len() - 1 ==> #[trigger] edge(g, p[i], p[i + 1])
}

spec fn forward(g: Seq<Seq<usize>>) -> bool {
    forall|u: int, k: int| 0 <= u < g.len() && 0 <= k < g[u].len() ==> u < #[trigger] g[u][k] < g.len()
}
// END SPEC

/* SKELETON · forward_walk_increases
  1. Base case p.len() == 2: a single edge p[0] -> p[1]. No call; step 3 alone finishes it.
  2. Step case p.len() > 2: call the lemma itself on p.drop_last(), the walk without its last
     vertex. Guard the call so that its `requires p.len() >= 2` holds; the frozen
     `decreases p.len()` is then met by itself.                                                R1
     The call's ensures is the induction hypothesis: the shorter walk ends higher than p[0].
     vstd already knows that p.drop_last() starts at p[0] and ends at p[p.len() - 2], and the
     verifier proves on its own that it is a walk.                                             R2
  3. In both cases, mention the LAST edge in exactly the shape of is_walk's trigger,
     edge(g, p[i], p[i + 1]), with a named index i: int = p.len() - 2. Then is_walk's forall
     fires, and forward(g) turns that edge into p[i] < p[i + 1] with no further help.          R3
  Checkpoints. Without step 2: "postcondition not satisfied" on the ensures. With the call but
  no guard: "precondition not satisfied" on the call (p.len() >= 2). Without step 3:
  "postcondition not satisfied" on the ensures. With step 3 written as
  edge(g, p[p.len() - 2], p.last()): "assertion failed" on that assert.
*/
// BEGIN SPEC
proof fn forward_walk_increases(g: Seq<Seq<usize>>, p: Seq<int>)
    requires
        forward(g),
        is_walk(g, p),
        p.len() >= 2,
    ensures
        p[0] < p.last(),
    decreases p.len(),
// END SPEC
{
    if p.len() > 2 {
        forward_walk_increases(g, p.drop_last());
    }
    // WHY: is_walk's forall fires only on the term edge(g, p[i], p[i + 1]); with p.last() or
    // p[p.len() - 1] in place of p[i + 1] it does not match.
    let i: int = p.len() - 2;
    assert(edge(g, p[i], p[i + 1]));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Induction on the walk: drop its last vertex, use the lemma on the shorter walk, then add
    back the last edge (R2).
H2. If p.len() > 2, call the lemma on p.drop_last() (R1's guard keeps its requires). It gives
    p[0] < p[p.len() - 2]. The last edge gives p[p.len() - 2] < p.last(), but is_walk only says
    so for a term edge(g, p[i], p[i + 1]) (R3).
H3. if p.len() > 2 { forward_walk_increases(g, p.drop_last()); }
    let i: int = p.len() - 2;
    assert(edge(g, p[i], p[i + 1]));
*/
