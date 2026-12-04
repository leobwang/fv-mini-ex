// M112 | Expand one BFS frontier | 20 min | nested loops, &mut Vec<bool> marks, exists witness in an invariant, no_duplicates, broadcast use, deep_view bridge
// GOAL
//   A graph on the vertices 0..n-1 (n = g.len()) is a Vec of adjacency lists: g[u] lists the
//   targets of u's edges (repeats and self-loops allowed), and g.deep_view() is the same lists as
//   a Seq<Seq<usize>>. wf(g.deep_view()) says every listed target is a vertex (< n);
//   edge(g.deep_view(), u, v) says u and v are vertices and v occurs in g[u]. A breadth-first
//   search (BFS) keeps one visited mark per vertex in vis and works layer by layer; frontier is
//   the current layer. Do one BFS step: mark every vertex v that has an edge from some frontier
//   vertex (frontier[j] -> v for some position j of frontier), and return next, the vertices
//   marked by this step that were unmarked before, each exactly once (s.no_duplicates(): no
//   value occurs twice in s). old(vis) and final(vis) are vis at the start and at the return.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

/* SKELETON · expand
  1. At file level, right after `verus! {`, make "push keeps what was there" known:
       broadcast use vstd::seq_lib::lemma_seq_contains_after_push;                            R4
  2. next = a new Vec, and the outer loop for i in 0..frontier.len(). Its invariants:
       wf and the bound on frontier, restated (loop isolation); vis.len() == g.len();
       the vis postcondition with frontier.len() replaced by i                                 W1
       the two postconditions about next, as they stand                                        W2
  3. In its body u = frontier[i], and the inner loop for k in 0..g[u].len(). Its invariants:
       the outer ones without the frontier bound, plus u < g.len()                             R1
       the vis invariant with a third disjunct: v is one of the first k entries of row u,
         exists|x: int| 0 <= x < k && g.deep_view()[u as int][x] == v                          W1
  4. Inner body: v = g[u][k], then the bridge assert on g.deep_view() at (u, k)             R2
     If !vis[v]: assert that next does not contain v yet, then vis.set(v, true), next.push(v). R3
  5. After the inner loop, for every vertex v: if v is in row u, name the term
     edge(g.deep_view(), u as int, v). One assert forall … implies … by { if … { … } } whose
     claim is the outer vis invariant at i + 1.                                                R5
  Checkpoints. Without step 1: "invariant not satisfied at end of loop body" on the inner
  `next@.contains` invariant. Without u < g.len(): "precondition not satisfied" on g[u][k],
  and "assertion failed" on the bridge assert. Without the bridge assert: "precondition not
  satisfied" on vis[v] and on vis.set(v, true). Without the not-contains assert: "invariant
  not satisfied at end of loop body" on the inner next@.no_duplicates(). Without step 5:
  "invariant not satisfied at end of loop body" on the outer vis invariant; with step 5 but no
  edge assert inside it: "assertion failed" on the assert forall.
*/
// BEGIN SPEC
spec fn wf(g: Seq<Seq<usize>>) -> bool {
    forall|u: int, k: int| 0 <= u < g.len() && 0 <= k < g[u].len() ==> #[trigger] g[u][k] < g.len()
}

spec fn edge(g: Seq<Seq<usize>>, u: int, v: int) -> bool {
    0 <= u < g.len() && 0 <= v < g.len() && g[u].contains(v as usize)
}

fn expand(g: &Vec<Vec<usize>>, vis: &mut Vec<bool>, frontier: &Vec<usize>) -> (next: Vec<usize>)
    requires
        wf(g.deep_view()),
        old(vis).len() == g.len(),
        forall|j: int| 0 <= j < frontier.len() ==> #[trigger] frontier[j] < g.len(),
    ensures
        final(vis).len() == g.len(),
        forall|v: int| 0 <= v < g.len() ==> #[trigger] final(vis)[v] == (old(vis)[v]
            || exists|j: int| 0 <= j < frontier.len() && #[trigger] edge(g.deep_view(), frontier[j] as int, v)),
        next@.no_duplicates(),
        forall|v: usize| #[trigger] next@.contains(v) <==> (v < g.len() && final(vis)[v as int] && !old(vis)[v as int]),
// END SPEC
{
    let mut next: Vec<usize> = Vec::new();
    for i in 0..frontier.len()
        invariant
            wf(g.deep_view()),
            forall|j: int| 0 <= j < frontier.len() ==> #[trigger] frontier[j] < g.len(),
            vis.len() == g.len(),
            forall|v: int| 0 <= v < g.len() ==> #[trigger] vis[v] == (old(vis)[v]
                || exists|j: int| 0 <= j < i && #[trigger] edge(g.deep_view(), frontier[j] as int, v)),
            next@.no_duplicates(),
            forall|v: usize| #[trigger] next@.contains(v) <==> (v < g.len() && vis[v as int] && !old(vis)[v as int]),
    {
        let u = frontier[i];
        for k in 0..g[u].len()
            invariant
                wf(g.deep_view()),
                u < g.len(),
                vis.len() == g.len(),
                forall|v: int| 0 <= v < g.len() ==> #[trigger] vis[v] == (old(vis)[v]
                    || (exists|j: int| 0 <= j < i && #[trigger] edge(g.deep_view(), frontier[j] as int, v))
                    || (exists|x: int| 0 <= x < k && #[trigger] g.deep_view()[u as int][x] == v)),
                next@.no_duplicates(),
                forall|v: usize| #[trigger] next@.contains(v) <==> (v < g.len() && vis[v as int] && !old(vis)[v as int]),
        {
            let v = g[u][k];
            // WHY: the exec read fires nothing; this deep_view term fires wf (so v < vis.len())
            // and is the witness for the third disjunct at x = k.
            assert(g.deep_view()[u as int][k as int] == v);
            if !vis[v] {
                // WHY: fires the next@.contains invariant at v; no_duplicates after the push
                // needs it.
                assert(!next@.contains(v));
                vis.set(v, true);
                next.push(v);
            }
        }
        // WHY: the exists over j < i + 1 needs the term edge(.., frontier[i], v) as its witness,
        // for every v found in row u; the verifier never builds it by itself.
        assert forall|v: int| 0 <= v < g.len() implies #[trigger] vis[v] == (old(vis)[v]
            || exists|j: int| 0 <= j < i + 1 && #[trigger] edge(g.deep_view(), frontier[j] as int, v)) by {
            if g.deep_view()[u as int].contains(v as usize) {
                assert(edge(g.deep_view(), u as int, v));
            }
        }
    }
    next
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two nested loops: over the frontier, then over the row g[u] of u = frontier[i]. Mark each
    unmarked target and push it onto next (W2). The marks grow like W1's table marks.
H2. Outer invariants: wf and the frontier bound restated, vis.len() == g.len(), the vis
    postcondition with frontier.len() replaced by i (W1), and the two next postconditions as
    they stand (W2). Inner: the same without the frontier bound, plus u < g.len() (R1) and a
    third disjunct "v is among the first k entries of row u". Body: the bridge assert (R2) and
    "next does not contain v" before the push (R3); file level: broadcast use the push lemma
    (R4). After the inner loop, turn "v is in row u" into the term edge(.., u, v) (R5).
H3. invariant wf(g.deep_view()),
        forall|j: int| 0 <= j < frontier.len() ==> #[trigger] frontier[j] < g.len(),
        vis.len() == g.len(),
        forall|v: int| 0 <= v < g.len() ==> #[trigger] vis[v] == (old(vis)[v]
            || exists|j: int| 0 <= j < i && #[trigger] edge(g.deep_view(), frontier[j] as int, v)),
        next@.no_duplicates(),
        forall|v: usize| #[trigger] next@.contains(v) <==> (v < g.len() && vis[v as int] && !old(vis)[v as int]),
    body: let u = frontier[i]; for k in 0..g[u].len() with the same invariants minus the
        frontier bound, plus u < g.len(), and the vis invariant's right side extended by
            || (exists|x: int| 0 <= x < k && #[trigger] g.deep_view()[u as int][x] == v)
        { let v = g[u][k]; assert(g.deep_view()[u as int][k as int] == v);
          if !vis[v] { assert(!next@.contains(v)); vis.set(v, true); next.push(v); } }
    after the inner loop:
        assert forall|v: int| 0 <= v < g.len() implies #[trigger] vis[v] == (old(vis)[v]
            || exists|j: int| 0 <= j < i + 1 && #[trigger] edge(g.deep_view(), frontier[j] as int, v)) by {
            if g.deep_view()[u as int].contains(v as usize) { assert(edge(g.deep_view(), u as int, v)); }
        }
    file level: broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
*/
