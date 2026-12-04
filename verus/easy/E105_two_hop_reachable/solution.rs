// E105 | Reachability by an explicit walk | 1-2 min | exists witness, seq! literal, triggers, walks and reachability
// GOAL
//   g: Seq<Seq<usize>> is a directed graph as adjacency lists (the view g.deep_view() of a
//   Vec<Vec<usize>>): the vertices are 0..n-1 with n = g.len(), and g[u] lists the targets of u's
//   edges (multi-edges and self-loops allowed). edge(g, u, v): u and v are vertices and v occurs in
//   g[u]. A walk p: Seq<int> has at least one vertex, all in range, and an edge from each entry to
//   the next (p.len() - 1 edges). walk_from_to(g, p, s, t): p is a walk with p[0] == s and
//   p.last() == t. reachable(g, s, t): some walk goes from s to t.
//   Prove: if a -> b and b -> c are edges, then c is reachable from a.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn edge(g: Seq<Seq<usize>>, u: int, v: int) -> bool {
    0 <= u < g.len() && 0 <= v < g.len() && g[u].contains(v as usize)
}

spec fn is_walk(g: Seq<Seq<usize>>, p: Seq<int>) -> bool {
    &&& p.len() >= 1
    &&& forall|i: int| 0 <= i < p.len() ==> 0 <= #[trigger] p[i] < g.len()
    &&& forall|i: int| 0 <= i < p.len() - 1 ==> edge(g, #[trigger] p[i], p[i + 1])
}

spec fn walk_from_to(g: Seq<Seq<usize>>, p: Seq<int>, s: int, t: int) -> bool {
    is_walk(g, p) && p[0] == s && p.last() == t
}

spec fn reachable(g: Seq<Seq<usize>>, s: int, t: int) -> bool {
    exists|p: Seq<int>| #[trigger] walk_from_to(g, p, s, t)
}
// END SPEC

/* SKELETON · two_hop
  1. Name the walk: the vertices a, b, c in order, as a sequence literal p: Seq<int>.          R2
     The requires give its two edges, one per consecutive pair.
  2. Assert that p goes from a to c, naming the term walk_from_to(g, p, a, c) itself: it is the
     trigger of the exists in reachable, so p becomes the witness.                          R1, R3
  Checkpoints. Without step 2: "postcondition not satisfied" on reachable(g, a, c). With
  walk_from_to's body asserted instead (is_walk(g, p) && p[0] == a && p.last() == c): the same
  error, though the assert itself verifies. With a walk that skips b (seq![a, c]): "assertion
  failed" on the assert.
*/
// BEGIN SPEC
proof fn two_hop(g: Seq<Seq<usize>>, a: int, b: int, c: int)
    requires
        edge(g, a, b),
        edge(g, b, c),
    ensures
        reachable(g, a, c),
// END SPEC
{
    let p = seq![a, b, c];
    // WHY: the assert must name walk_from_to(g, p, a, c), the trigger of reachable's exists.
    assert(walk_from_to(g, p, a, c));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. reachable is an exists over walks, and the verifier never guesses a walk: give it one (R1).
H2. The walk is the three vertices a, b, c as a seq! literal (R2). Assert walk_from_to at it, not
    walk_from_to's unfolded body, so the exists's trigger fires (R3).
H3. let p = seq![a, b, c]; assert(walk_from_to(g, p, a, c));
*/
