// H060 | BFS shortest distances | 45-90 min | queue BFS, while loop over a growing Vec, ghost Set count, set_lib, sorted-queue invariant, exists witnesses with choose, walk induction, deep_view bridge [R26]
// GOAL
//   A graph on the vertices 0..n-1 (n = g.len()) is a Vec of adjacency lists: g[u] lists the
//   targets of u's edges (repeats and self-loops allowed), and g.deep_view() is the same lists as
//   a Seq<Seq<usize>>. wf(g.deep_view()) says every listed target is a vertex (< n);
//   edge(g.deep_view(), u, v) says u and v are vertices and v occurs in g[u]. A walk p is a
//   nonempty sequence of vertices with an edge from each one to the next (is_walk); it has
//   p.len() - 1 edges. walk_from_to(.., p, s, t) says p runs from s to t, and reachable(.., s, t)
//   says some walk does. Run a breadth-first search (BFS) from s and return dist, one entry per
//   vertex: dist[v] is the fewest edges on any walk from s to v (so dist[s] == 0), and u64::MAX
//   (standing for infinity) exactly when no walk from s reaches v. The spec states it in three
//   parts: the u64::MAX entries are the unreachable vertices; every other dist[v] is the length
//   of some walk from s to v (a witness); and every walk from s to v has at least dist[v] edges
//   (a lower bound). n <= 1_000_000 keeps every finite distance far below u64::MAX.
//
// GUIDE
//   Entries R1–R7, W1 and W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used (it also plans
//   the two milestones).
//   To try a checkpoint, copy this file, edit the copy and run `tools/check-file <copy>`.

use vstd::prelude::*;
use vstd::set_lib::{set_int_range, lemma_len_subset};

verus! {

/* SKELETON · bfs
  The queue is a Vec q with a cursor head: q[head..] waits, q[..head] is done. A vertex gets its
  label (dist[v] != u64::MAX) when it is discovered, and is pushed onto q at the same moment.
  Do the two milestones below bfs first.
  A. lemma_queue_fits: a set of vertices has at most n members. One set_lib call comparing it
     with set_int_range(0, n).                                                                R1
  B. lemma_potential: if dist[s] == 0 and no edge u -> w raises the label by more than one,
     every walk from s to v has at least dist[v] edges. Induction on p.len(): name
     i = p.len() - 2, assert the last edge term edge(g, p[i], p[i + 1]), and call the lemma on
     p.drop_last(), which ends at p[i].                                                       R2
  C. bfs itself.
  1. dist = vec![u64::MAX; n], then dist[s] = 0; q = a new Vec, push s; head = 0; a ghost Set D
     of the labelled vertices, {s} at first. Two asserts make the exists invariants true at
     entry: s's one-vertex walk seq![s as int], and q[0] == s.                             R5 R6
  2. The outer loop `while head < q.len()` with `decreases n - head`.                         R3
     Its invariants, by role:
       restated requires  wf, s < n, and n == g.len() <= 1_000_000
       labels             dist.len() == n, dist[s] == 0
       counting           D.len() == q.len(); D contains exactly the labelled vertices        R4
       queue holds        every labelled v is some q[a]                                       R6
       queue entries      every q[a] is a vertex, with dist[q[a]] <= a
       sorted             dist never decreases along q (trigger the pair on q[a], q[b])       R7
       near               if head < q.len(), every q[a] has dist <= dist[q[head]] + 1         R7
       done               for every a < head and x < g.deep_view()[q[a] as int].len(), the
                          target t = g.deep_view()[q[a] as int][x] is labelled, with dist[t] <=
                          dist[q[a]] + 1. Trigger: that row read (cheatsheet Traps)
       witnesses          every labelled v has a walk from s with exactly dist[v] edges       R5
  3. Body: call lemma_queue_fits on D. Now q.len() <= n, so the measure stays >= 0 and
     dist[u] + 1 is small. Then u = q[head] and du1 = dist[u] + 1.                         R1 W1
  4. The inner loop for k in 0..g[u].len(). Its invariants: the outer ones copied (it changes
     dist, q and D), with near stated against du1; plus head < q.len(), q[head] == u,
     du1 == dist[u] + 1 <= n, and "the row so far is done": every g[u][x] with x < k is
     labelled, with dist <= du1.                                                              W2
  5. Inner body: v = g[u][k] and the bridge assert on g.deep_view() at (u, k). If v has no
     label: snapshot q, choose u's witness walk p and assert the walk p.push(v) to v (R5);
     dist.set(v, du1), q.push(v), and v joins D (R4). Then one assert forall … implies … by { }
     re-proves "queue holds": v sits at the last index, the others at their old index (R6).
  6. head = head + 1.
  7. After the loop every labelled vertex is done, so no edge raises a label by more than one:
     Verus sees that by itself. One assert forall over v and p, calling lemma_potential, gives
     the lower bound; the other two postconditions follow.                                    R2
  Checkpoints. In lemma_queue_fits without the call, and in lemma_potential without the edge
  assert or without the recursive call: "postcondition not satisfied". In bfs: without the walk
  assert of step 1, "invariant not satisfied before loop" on the witnesses; without q[0] == s,
  the same on "queue holds". Without the lemma_queue_fits call: "decreases not satisfied at end
  of loop" on the while, and "invariant not satisfied before loop" on the inner du1 invariant.
  Without the bridge assert: "precondition not satisfied" on dist[v], and "assertion failed" on
  the walk assert. Without the walk assert: "invariant not satisfied at end of loop body" on the
  inner witnesses. Without the assert forall of step 5: the same on the inner "queue holds".
  Without step 7: "postcondition not satisfied" on the reachable clause and the lower bound.
  (Measured on problem.rs, which ./check runs at rlimit 10. solution.rs is checked at rlimit 5;
  there some checkpoints also add "Resource limit (rlimit) exceeded" on the inner loop.)
*/
// BEGIN SPEC
spec fn wf(g: Seq<Seq<usize>>) -> bool {
    forall|u: int, k: int| 0 <= u < g.len() && 0 <= k < g[u].len() ==> #[trigger] g[u][k] < g.len()
}

spec fn edge(g: Seq<Seq<usize>>, u: int, v: int) -> bool {
    0 <= u < g.len() && 0 <= v < g.len() && g[u].contains(v as usize)
}

spec fn is_walk(g: Seq<Seq<usize>>, p: Seq<int>) -> bool {
    &&& p.len() >= 1
    &&& forall|i: int| 0 <= i < p.len() ==> 0 <= #[trigger] p[i] < g.len()
    &&& forall|i: int| 0 <= i < p.len() - 1 ==> #[trigger] edge(g, p[i], p[i + 1])
}

spec fn walk_from_to(g: Seq<Seq<usize>>, p: Seq<int>, s: int, t: int) -> bool {
    is_walk(g, p) && p[0] == s && p.last() == t
}

spec fn reachable(g: Seq<Seq<usize>>, s: int, t: int) -> bool {
    exists|p: Seq<int>| #[trigger] walk_from_to(g, p, s, t)
}

fn bfs(g: &Vec<Vec<usize>>, s: usize) -> (dist: Vec<u64>)
    requires
        wf(g.deep_view()),
        s < g.len(),
        g.len() <= 1_000_000,
    ensures
        dist.len() == g.len(),
        dist[s as int] == 0,
        forall|v: int| 0 <= v < g.len() ==>
            (#[trigger] dist[v] == u64::MAX <==> !reachable(g.deep_view(), s as int, v)),
        forall|v: int| 0 <= v < g.len() && #[trigger] dist[v] != u64::MAX ==>
            exists|p: Seq<int>| #[trigger] walk_from_to(g.deep_view(), p, s as int, v) && p.len() == dist[v] + 1,
        forall|v: int, p: Seq<int>| 0 <= v < g.len() && #[trigger] walk_from_to(g.deep_view(), p, s as int, v) ==>
            p.len() - 1 >= dist[v],
// END SPEC
{
    let n = g.len();
    let mut dist: Vec<u64> = vec![u64::MAX; n];
    dist.set(s, 0);
    let mut q: Vec<usize> = Vec::new();
    q.push(s);
    let ghost mut D: Set<int> = Set::empty().insert(s as int);
    assert(walk_from_to(g.deep_view(), seq![s as int], s as int, s as int));
    assert(q[0] == s);
    let mut head: usize = 0;
    while head < q.len()
        invariant
            wf(g.deep_view()),
            s < n,
            n == g.len() <= 1_000_000,
            dist.len() == n,
            dist[s as int] == 0,
            D.len() == q.len(),
            forall|v: int| #[trigger] D.contains(v) <==> (0 <= v < n && dist[v] != u64::MAX),
            forall|v: int| 0 <= v < n && #[trigger] dist[v] != u64::MAX ==>
                exists|a: int| 0 <= a < q.len() && #[trigger] q[a] == v,
            forall|a: int| 0 <= a < q.len() ==> #[trigger] q[a] < n && dist[q[a] as int] <= a,
            forall|a: int, b: int| #![trigger q[a], q[b]] 0 <= a <= b < q.len() ==> dist[q[a] as int] <= dist[q[b] as int],
            head < q.len() ==> forall|a: int| 0 <= a < q.len() ==> #[trigger] dist[q[a] as int] <= dist[q[head as int] as int] + 1,
            forall|a: int, x: int| 0 <= a < head && 0 <= x < g.deep_view()[q[a] as int].len() ==>
                dist[#[trigger] g.deep_view()[q[a] as int][x] as int] != u64::MAX
                && dist[g.deep_view()[q[a] as int][x] as int] <= dist[q[a] as int] + 1,
            forall|v: int| 0 <= v < n && #[trigger] dist[v] != u64::MAX ==>
                exists|p: Seq<int>| #[trigger] walk_from_to(g.deep_view(), p, s as int, v) && p.len() == dist[v] + 1,
        decreases n - head,
    {
        // WHY: q.len() == D.len() <= n bounds head (the measure) and dist[u] <= head (the + 1).
        proof { lemma_queue_fits(D, n as int); }
        let u = q[head];
        let du1 = dist[u] + 1;
        for k in 0..g[u].len()
            invariant
                wf(g.deep_view()),
                n == g.len(),
                dist.len() == n,
                dist[s as int] == 0,
                head < q.len(),
                q[head as int] == u,
                du1 == dist[u as int] + 1 <= n,
                s < n,
                D.len() == q.len(),
                forall|v: int| #[trigger] D.contains(v) <==> (0 <= v < n && dist[v] != u64::MAX),
                forall|v: int| 0 <= v < n && #[trigger] dist[v] != u64::MAX ==>
                    exists|a: int| 0 <= a < q.len() && #[trigger] q[a] == v,
                forall|a: int| 0 <= a < q.len() ==> #[trigger] q[a] < n && dist[q[a] as int] <= a,
                forall|a: int, b: int| #![trigger q[a], q[b]] 0 <= a <= b < q.len() ==> dist[q[a] as int] <= dist[q[b] as int],
                forall|a: int| 0 <= a < q.len() ==> #[trigger] dist[q[a] as int] <= du1,
                forall|a: int, x: int| 0 <= a < head && 0 <= x < g.deep_view()[q[a] as int].len() ==>
                    dist[#[trigger] g.deep_view()[q[a] as int][x] as int] != u64::MAX
                    && dist[g.deep_view()[q[a] as int][x] as int] <= dist[q[a] as int] + 1,
                forall|x: int| 0 <= x < k ==>
                    dist[#[trigger] g.deep_view()[u as int][x] as int] != u64::MAX
                    && dist[g.deep_view()[u as int][x] as int] <= du1,
                forall|v: int| 0 <= v < n && #[trigger] dist[v] != u64::MAX ==>
                    exists|p: Seq<int>| #[trigger] walk_from_to(g.deep_view(), p, s as int, v) && p.len() == dist[v] + 1,
        {
            let v = g[u][k];
            // WHY: the exec read fires nothing; this deep_view term fires wf (so v < n) and is
            // the term the "row so far done" invariant needs at x = k.
            assert(g.deep_view()[u as int][k as int] == v);
            if dist[v] == u64::MAX {
                let ghost q1 = q@;
                let ghost p = choose|p: Seq<int>| #[trigger] walk_from_to(g.deep_view(), p, s as int, u as int)
                    && p.len() == dist[u as int] + 1;
                // WHY: the witnesses invariant at v is an exists; only this term instantiates it.
                assert(walk_from_to(g.deep_view(), p.push(v as int), s as int, v as int));
                dist.set(v, du1);
                q.push(v);
                proof { D = D.insert(v as int); }
                // WHY: an exists invariant needs its witness named again after the push: the
                // new last index for v, the old index (from the snapshot) for everyone else.
                assert forall|w: int| 0 <= w < n && #[trigger] dist[w] != u64::MAX implies
                    exists|a: int| 0 <= a < q.len() && #[trigger] q[a] == w by {
                    if w == v {
                        assert(q[q.len() - 1] == w);
                    } else {
                        let a = choose|a: int| 0 <= a < q1.len() && #[trigger] q1[a] == w;
                        assert(q[a] == w);
                    }
                }
            }
        }
        head = head + 1;
    }
    // At head == q.len() every labelled vertex is done: no edge raises a label by more than one.
    assert forall|v: int, p: Seq<int>| 0 <= v < n && #[trigger] walk_from_to(g.deep_view(), p, s as int, v) implies
        dist[v] != u64::MAX && p.len() - 1 >= dist[v] by {
        lemma_potential(g.deep_view(), dist@, s as int, p, v);
    }
    dist
}

// MILESTONE (optional: change or delete)
// A set of vertices has at most n members: the counting that bounds the queue.
proof fn lemma_queue_fits(D: Set<int>, n: int)
    requires
        0 <= n,
        forall|v: int| #[trigger] D.contains(v) ==> 0 <= v < n,
    ensures
        D.len() <= n,
{
    lemma_len_subset(D, set_int_range(0, n));
}

// MILESTONE (optional: change or delete)
// The lower bound: if no edge raises a label by more than one, a walk from s (label 0) to v
// has at least dist[v] edges, and v has a label.
proof fn lemma_potential(g: Seq<Seq<usize>>, dist: Seq<u64>, s: int, p: Seq<int>, v: int)
    requires
        dist.len() == g.len(),
        0 <= s < dist.len(),
        dist[s] == 0,
        forall|u: int, w: int| #[trigger] edge(g, u, w) && dist[u] != u64::MAX ==>
            dist[w] != u64::MAX && dist[w] <= dist[u] + 1,
        walk_from_to(g, p, s, v),
    ensures
        dist[v] != u64::MAX,
        dist[v] <= p.len() - 1,
    decreases p.len(),
{
    if p.len() > 1 {
        let i: int = p.len() - 2;
        // WHY: is_walk's edge forall fires only on a term edge(g, p[i], p[i + 1]); the lemma's
        // hypothesis then fires on the same term.
        assert(edge(g, p[i], p[i + 1]));
        lemma_potential(g, dist, s, p.drop_last(), p[i]);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. BFS with a Vec as the queue and dist as the visited mark: a vertex is labelled and pushed
    once, when first seen from the vertex being scanned. The queue's labels never decrease and
    span at most two values (R7); that is why a label, once set, is the shortest. The proof has
    three threads: termination by counting labelled vertices (R1, R3, R4; W1), witness walks built
    by extending the parent's (R5), and the lower bound by induction over walks (R2).
H2. lemma_queue_fits: lemma_len_subset(D, set_int_range(0, n)). lemma_potential: as in R2, on
    edge instead of succ. Outer invariants: the nine roles of SKELETON step 2. The inner loop
    repeats them (W2), swaps near for "every q[a] has dist <= du1", and adds "row so far done". Each
    discovery needs three asserts: the extended walk (R5), and the two witnesses of "queue holds"
    inside an assert forall (R6).
H3. outer invariant
        wf(g.deep_view()), s < n, n == g.len() <= 1_000_000, dist.len() == n, dist[s as int] == 0,
        D.len() == q.len(),
        forall|v: int| #[trigger] D.contains(v) <==> (0 <= v < n && dist[v] != u64::MAX),
        forall|v: int| 0 <= v < n && #[trigger] dist[v] != u64::MAX ==>
            exists|a: int| 0 <= a < q.len() && #[trigger] q[a] == v,
        forall|a: int| 0 <= a < q.len() ==> #[trigger] q[a] < n && dist[q[a] as int] <= a,
        forall|a: int, b: int| #![trigger q[a], q[b]] 0 <= a <= b < q.len() ==> dist[q[a] as int] <= dist[q[b] as int],
        head < q.len() ==> forall|a: int| 0 <= a < q.len() ==> #[trigger] dist[q[a] as int] <= dist[q[head as int] as int] + 1,
        forall|a: int, x: int| 0 <= a < head && 0 <= x < g.deep_view()[q[a] as int].len() ==>
            dist[#[trigger] g.deep_view()[q[a] as int][x] as int] != u64::MAX
            && dist[g.deep_view()[q[a] as int][x] as int] <= dist[q[a] as int] + 1,
        forall|v: int| 0 <= v < n && #[trigger] dist[v] != u64::MAX ==>
            exists|p: Seq<int>| #[trigger] walk_from_to(g.deep_view(), p, s as int, v) && p.len() == dist[v] + 1,
    decreases n - head
    inner, new or changed: head < q.len(), q[head as int] == u, du1 == dist[u as int] + 1 <= n,
        forall|a: int| 0 <= a < q.len() ==> #[trigger] dist[q[a] as int] <= du1,
        forall|x: int| 0 <= x < k ==> dist[#[trigger] g.deep_view()[u as int][x] as int] != u64::MAX
            && dist[g.deep_view()[u as int][x] as int] <= du1,
    discovery: let ghost q1 = q@;
        let ghost p = choose|p: Seq<int>| #[trigger] walk_from_to(g.deep_view(), p, s as int, u as int)
            && p.len() == dist[u as int] + 1;
        assert(walk_from_to(g.deep_view(), p.push(v as int), s as int, v as int));
        dist.set(v, du1); q.push(v); proof { D = D.insert(v as int); }
        assert forall|w: int| 0 <= w < n && #[trigger] dist[w] != u64::MAX implies
            exists|a: int| 0 <= a < q.len() && #[trigger] q[a] == w by {
            if w == v { assert(q[q.len() - 1] == w); }
            else { let a = choose|a: int| 0 <= a < q1.len() && #[trigger] q1[a] == w; assert(q[a] == w); }
        }
    after the loop: assert forall|v: int, p: Seq<int>| 0 <= v < n
        && #[trigger] walk_from_to(g.deep_view(), p, s as int, v) implies
        dist[v] != u64::MAX && p.len() - 1 >= dist[v] by { lemma_potential(g.deep_view(), dist@, s as int, p, v); }
*/
