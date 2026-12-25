// H062 | Dijkstra with a linear minimum scan, O(n^2 + m) | 1.5-2 h | weighted walks, choose with two binders, witness extension, min-scan selection, loop ensures at break, ghost Set termination, potential lemma, milestones [R27]
// GOAL
//   g: Vec<Vec<(usize, u64)>> is a directed graph with weights: the vertices are 0..n-1 with
//   n = g.len(), and g[u][k] = (v, w) is u's k-th out-edge, to v, of weight w (multi-edges and
//   self-loops allowed). wf(g): every target is < n and every weight is <= 1_000_000. A weighted
//   walk is a vertex sequence p (at least one vertex, all < n) with an edge-index sequence ks, one
//   entry per step: g[p[i]][ks[i]] is an edge from p[i] to p[i + 1]. weight(g, p, ks) is the sum
//   of the weights of those edges, and wwalk_from_to(g, p, ks, s, t) says the walk goes from s to
//   t. INF = u64::MAX means "no walk". Also n <= 100_000, so every distance the algorithm
//   computes stays below n * 1_000_000 <= 10^11 and never overflows or meets INF. Return dist
//   with dist.len() == n and dist[s] == 0, where every dist[v] != INF is the weight of some walk
//   from s to v; every edge u -> v of weight w with dist[u] != INF has dist[v] != INF and
//   dist[v] <= dist[u] + w; and dist[v] != INF and dist[v] <= weight for every walk from s to v.
//   So dist[v] is the least walk weight, INF iff v is unreachable. Use dense Dijkstra: settle the
//   unsettled vertex of least finite dist (an O(n) scan), relax its out-edges, repeat until no
//   unsettled vertex has a finite dist. With m edges in all this takes O(n^2 + m) time: parallel edges
//   are allowed, so m can be larger than n^2. The check does not see the running time.
//
// GUIDE
//   Entries R1–R9: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used (it also plans
//   the milestones, where most of the work is). To try a checkpoint, copy this file, edit the copy
//   and run `tools/check-file <copy>`.

use vstd::prelude::*;
use vstd::set_lib::{set_int_range, lemma_len_subset};

verus! {

/* SKELETON · dijkstra
  The milestones below dijkstra carry most of the work; their statements are the invariant.
  They use four helper predicates, defined first below dijkstra: walks_ok, bounded, ordered and
  tight (finished definitions, no hole).
  A. lemma_potential (gives the last ensures from the edge clause): induction on the walk with
     decreases ks.len(). If ks is not empty, name i = ks.len() - 1, call the lemma on
     p.drop_last(), ks.drop_last(), ending at p[i], then assert the last step's edge
     g[p[i]][ks[i]].0 == p[i + 1], so that the edge `requires` fires at it.                     R1
  B. select_min: one scan for i in 0..n, keeping the best index so far (sentinel n: none yet)
     and its distance bd. Invariants:                                                           R2
       best == n ==> bd == INF;  best < n ==> best is unsettled and dist[best] == bd != INF
       every unsettled vertex scanned so far has bd <= its dist
  C. relax: du = dist[u] before the loop, then for i in 0..g[u].len(): read (v, w) = g[u][i]
     with the bridge assert, nd = du + w, and if nd < dist[v], set dist[v] = nd.                R3
       Invariants: the `requires`, restated over the current dist (loop isolation), with
       dist[u] == du; and u's out-edges scanned so far are tight (forall|k| 0 <= k < i ..).
       A `let ghost gv = g.deep_view();` with the invariant gv == g.deep_view() keeps them short.
       Before the set, in a proof block: choose u's walk (p, ks)                                R4
       push v on p and i on ks; assert both drop_lasts, then the new wwalk_from_to term.        R5
  D. dijkstra itself.
     1. dist = vec![INF; n] with dist[s] = 0, done = vec![false; n]. s's walk is seq![s] with
        no edges: assert its wwalk_from_to term.                                                W1
     2. A ghost Set settled (empty) mirrors done. One `loop` with decreases n - settled.len():
        select_min, break if it returns n, else lemma_len_subset, done[u] = true, insert u
        into settled, and relax with Ghost(settled.len()). Keep this order: lemma_len_subset
        takes settled.insert(u) before the insert, and relax requires done[u] and c equal to
        the new settled.len().                                                                  R7
     3. Invariants: the `requires` restated; lengths; dist[s] == 0; done[x] <==> settled has x
        (trigger done[x]); settled is a subset of 0..n; walks_ok; bounded by settled.len();
        ordered; every settled vertex is tight. A loop `ensures`: every unsettled vertex is
        INF, which holds at the break.                                                          R6
     4. After the loop: an `assert forall` over the edges, firing tight at u by asserting
        done[u]; an `assert forall` over the walks that calls lemma_potential.              R8, R9
  Checkpoints. In lemma_potential, without the recursive call: "postcondition not satisfied" on
  `d[t] != u64::MAX` and on `d[t] <= weight(g, p, ks)`; without the edge assert, on the first of
  the two only. In relax, without the bridge assert: "possible arithmetic underflow/overflow" on
  `du + w` and "precondition not satisfied" on dist[v]; without either drop_last assert or the
  new walk's assert: "invariant not satisfied at end of loop body" on walks_ok (if you add your
  own assert(weight(..) == nd) after them, a missing drop_last assert fails on it instead:
  "assertion failed"). In dijkstra, without s's walk: "invariant not satisfied before loop" on
  walks_ok; without the lemma_len_subset call: "decreases not satisfied at end of loop" and
  "precondition not satisfied" on the relax call; without the subset invariant: "precondition
  not satisfied" on lemma_len_subset; without assert(done[u]): "assertion failed" on
  assert(tight(..)); with no loop `ensures`: "assertion failed" on assert(done[u]).
*/
// BEGIN SPEC
spec fn wf(g: Seq<Seq<(usize, u64)>>) -> bool {
    forall|u: int, k: int| 0 <= u < g.len() && 0 <= k < g[u].len() ==>
        (#[trigger] g[u][k]).0 < g.len() && g[u][k].1 <= 1_000_000
}

spec fn is_wwalk(g: Seq<Seq<(usize, u64)>>, p: Seq<int>, ks: Seq<int>) -> bool {
    &&& p.len() >= 1
    &&& ks.len() == p.len() - 1
    &&& forall|i: int| 0 <= i < p.len() ==> 0 <= #[trigger] p[i] < g.len()
    &&& forall|i: int| 0 <= i < ks.len() ==>
            0 <= #[trigger] ks[i] < g[p[i]].len() && g[p[i]][ks[i]].0 == p[i + 1]
}

spec fn weight(g: Seq<Seq<(usize, u64)>>, p: Seq<int>, ks: Seq<int>) -> int
    decreases ks.len(),
{
    if ks.len() == 0 {
        0
    } else {
        weight(g, p.drop_last(), ks.drop_last()) + g[p[ks.len() - 1]][ks.last()].1
    }
}

spec fn wwalk_from_to(g: Seq<Seq<(usize, u64)>>, p: Seq<int>, ks: Seq<int>, s: int, t: int) -> bool {
    is_wwalk(g, p, ks) && p[0] == s && p.last() == t
}

fn dijkstra(g: &Vec<Vec<(usize, u64)>>, s: usize) -> (dist: Vec<u64>)
    requires
        wf(g.deep_view()),
        s < g.len(),
        g.len() <= 100_000,
    ensures
        dist.len() == g.len(),
        dist[s as int] == 0,
        forall|v: int| 0 <= v < dist.len() && #[trigger] dist[v] != u64::MAX ==>
            exists|p: Seq<int>, ks: Seq<int>|
                #[trigger] wwalk_from_to(g.deep_view(), p, ks, s as int, v)
                && weight(g.deep_view(), p, ks) == dist[v],
        forall|u: int, k: int|
            0 <= u < g.len() && 0 <= k < g.deep_view()[u].len() && dist[u] != u64::MAX ==>
                dist[(#[trigger] g.deep_view()[u][k]).0 as int] != u64::MAX
                && dist[g.deep_view()[u][k].0 as int] <= dist[u] + g.deep_view()[u][k].1,
        forall|p: Seq<int>, ks: Seq<int>, t: int|
            #[trigger] wwalk_from_to(g.deep_view(), p, ks, s as int, t) ==>
                dist[t] != u64::MAX && dist[t] <= weight(g.deep_view(), p, ks),
// END SPEC
{
    let n = g.len();
    let mut dist: Vec<u64> = vec![u64::MAX; n];
    let mut done: Vec<bool> = vec![false; n];
    dist.set(s, 0);
    proof {
        // WHY: walks_ok needs a witness for s before the loop: the walk with one vertex.
        assert(wwalk_from_to(g.deep_view(), seq![s as int], Seq::<int>::empty(), s as int, s as int));
    }
    let ghost mut settled: Set<int> = Set::empty();
    loop
        invariant
            n == g.len(), wf(g.deep_view()), s < n, n <= 100_000,
            dist.len() == n, done.len() == n,
            dist[s as int] == 0,
            forall|x: int| 0 <= x < n ==> (#[trigger] done[x] <==> settled.contains(x)),
            settled.subset_of(set_int_range(0, n as int)),
            walks_ok(g.deep_view(), s as int, dist@),
            bounded(dist@, settled.len() as int),
            ordered(dist@, done@),
            forall|x: int| 0 <= x < n && #[trigger] done[x] ==> tight(g.deep_view(), dist@, x),
        ensures
            forall|y: int| 0 <= y < n && !#[trigger] done[y] ==> dist[y] == u64::MAX,
        decreases n - settled.len(),
    {
        let u = select_min(&dist, &done);
        if u == n {
            break;
        }
        proof {
            // WHY: settled.len() < n, so the measure stays >= 0 and the bound stays below 10^11.
            lemma_len_subset(settled.insert(u as int), set_int_range(0, n as int));
        }
        done.set(u, true);
        proof {
            settled = settled.insert(u as int);
        }
        relax(g, &mut dist, &done, u, Ghost(s as int), Ghost(settled.len() as int));
    }
    proof {
        let gv = g.deep_view();
        assert forall|u: int, k: int| 0 <= u < gv.len() && 0 <= k < gv[u].len() && dist[u] != u64::MAX
            implies dist[(#[trigger] gv[u][k]).0 as int] != u64::MAX
                && dist[gv[u][k].0 as int] <= dist[u] + gv[u][k].1 by {
            // WHY: the term done[u] fires the loop's ensures (u is settled) and then tight at u.
            assert(done[u]);
            assert(tight(gv, dist@, u));
        }
        assert forall|p: Seq<int>, ks: Seq<int>, t: int|
            #[trigger] wwalk_from_to(gv, p, ks, s as int, t) implies
                dist[t] != u64::MAX && dist[t] <= weight(gv, p, ks) by {
            lemma_potential(gv, dist@, s as int, p, ks, t);
        }
    }
    dist
}

// HELPER DEFINITIONS (finished, no hole; change them if you change the milestones)
// The invariant's parts. walks_ok: every finite d[v] is the weight of a walk from s to v.
// bounded: every finite d[v] is <= c * 1_000_000. ordered: settled distances are <= unsettled
// ones. tight(g, d, u): every out-edge of u satisfies the edge clause of the ensures.
spec fn walks_ok(g: Seq<Seq<(usize, u64)>>, s: int, d: Seq<u64>) -> bool {
    forall|v: int| 0 <= v < d.len() && #[trigger] d[v] != u64::MAX ==>
        exists|p: Seq<int>, ks: Seq<int>|
            #[trigger] wwalk_from_to(g, p, ks, s, v) && weight(g, p, ks) == d[v]
}

spec fn bounded(d: Seq<u64>, c: int) -> bool {
    forall|v: int| 0 <= v < d.len() && #[trigger] d[v] != u64::MAX ==> d[v] <= c * 1_000_000
}

spec fn ordered(d: Seq<u64>, done: Seq<bool>) -> bool {
    forall|x: int, y: int| 0 <= x < d.len() && 0 <= y < d.len() && #[trigger] done[x] && !#[trigger] done[y]
        ==> d[x] <= d[y]
}

spec fn tight(g: Seq<Seq<(usize, u64)>>, d: Seq<u64>, u: int) -> bool {
    forall|k: int| 0 <= k < g[u].len() ==>
        d[(#[trigger] g[u][k]).0 as int] != u64::MAX && d[g[u][k].0 as int] <= d[u] + g[u][k].1
}

// MILESTONE (optional: change or delete)
// The potential lemma: d[s] == 0 and the edge clause give d[t] <= weight for every walk to t.
proof fn lemma_potential(g: Seq<Seq<(usize, u64)>>, d: Seq<u64>, s: int, p: Seq<int>, ks: Seq<int>, t: int)
    requires
        d.len() == g.len(),
        d[s] == 0,
        forall|u: int, k: int| 0 <= u < g.len() && 0 <= k < g[u].len() && d[u] != u64::MAX ==>
            d[(#[trigger] g[u][k]).0 as int] != u64::MAX && d[g[u][k].0 as int] <= d[u] + g[u][k].1,
        wwalk_from_to(g, p, ks, s, t),
    ensures
        d[t] != u64::MAX,
        d[t] <= weight(g, p, ks),
    decreases ks.len(),
{
    if ks.len() > 0 {
        let i: int = ks.len() - 1;
        lemma_potential(g, d, s, p.drop_last(), ks.drop_last(), p[i]);
        // WHY: names the last edge's term g[p[i]][ks[i]], which fires the edge `requires`.
        assert(g[p[i]][ks[i]].0 == p[i + 1]);
    }
}

// MILESTONE (optional: change or delete)
// The unsettled vertex of least finite distance, or dist.len() if every unsettled one is INF.
fn select_min(dist: &Vec<u64>, done: &Vec<bool>) -> (u: usize)
    requires
        dist.len() == done.len(),
    ensures
        u <= dist.len(),
        u == dist.len() ==> forall|y: int| 0 <= y < dist.len() && !#[trigger] done[y] ==> dist[y] == u64::MAX,
        u < dist.len() ==> !done[u as int] && dist[u as int] != u64::MAX
            && forall|y: int| 0 <= y < dist.len() && !#[trigger] done[y] ==> dist[u as int] <= dist[y],
{
    let n = dist.len();
    let mut best: usize = n;
    let mut bd: u64 = u64::MAX;
    for i in 0..n
        invariant
            n == dist.len(), n == done.len(),
            best <= n,
            best == n ==> bd == u64::MAX,
            best < n ==> !done[best as int] && dist[best as int] == bd && bd != u64::MAX,
            forall|y: int| 0 <= y < i && !#[trigger] done[y] ==> bd <= dist[y],
    {
        if !done[i] && dist[i] < bd {
            best = i;
            bd = dist[i];
        }
    }
    best
}

// MILESTONE (optional: change or delete)
// Relax every out-edge of the vertex u just settled. c is settled.len() after inserting u.
fn relax(g: &Vec<Vec<(usize, u64)>>, dist: &mut Vec<u64>, done: &Vec<bool>, u: usize,
    Ghost(s): Ghost<int>, Ghost(c): Ghost<int>)
    requires
        wf(g.deep_view()),
        old(dist).len() == g.len(), done.len() == g.len(),
        u < g.len(), done[u as int], old(dist)[u as int] != u64::MAX,
        old(dist)[u as int] + 1_000_000 <= c * 1_000_000, c <= 100_000,
        0 <= s < g.len(), old(dist)[s] == 0,
        forall|x: int| 0 <= x < g.len() && #[trigger] done[x] ==> old(dist)[x] <= old(dist)[u as int],
        walks_ok(g.deep_view(), s, old(dist)@),
        bounded(old(dist)@, c),
        ordered(old(dist)@, done@),
        forall|x: int| 0 <= x < g.len() && #[trigger] done[x] && x != u ==> tight(g.deep_view(), old(dist)@, x),
    ensures
        final(dist).len() == g.len(),
        final(dist)[s] == 0,
        walks_ok(g.deep_view(), s, final(dist)@),
        bounded(final(dist)@, c),
        ordered(final(dist)@, done@),
        forall|x: int| 0 <= x < g.len() && #[trigger] done[x] ==> tight(g.deep_view(), final(dist)@, x),
{
    let du = dist[u];
    let ghost gv = g.deep_view();
    for i in 0..g[u].len()
        invariant
            gv == g.deep_view(), wf(gv),
            dist.len() == g.len(), done.len() == g.len(),
            u < g.len(), done[u as int], dist[u as int] == du, du != u64::MAX,
            du + 1_000_000 <= c * 1_000_000, c <= 100_000,
            0 <= s < g.len(), dist[s] == 0,
            forall|x: int| 0 <= x < g.len() && #[trigger] done[x] ==> dist[x] <= du,
            walks_ok(gv, s, dist@),
            bounded(dist@, c),
            ordered(dist@, done@),
            forall|x: int| 0 <= x < g.len() && #[trigger] done[x] && x != u ==> tight(gv, dist@, x),
            forall|k: int| 0 <= k < i ==>
                dist[(#[trigger] gv[u as int][k]).0 as int] != u64::MAX
                && dist[gv[u as int][k].0 as int] <= du + gv[u as int][k].1,
    {
        let (v, w) = g[u][i];
        // WHY: the exec read g[u][i] does not fire wf(g.deep_view()); this term does.
        assert(gv[u as int][i as int] == (v, w));
        let nd = du + w;
        if nd < dist[v] {
            proof {
                let (p, ks) = choose|p: Seq<int>, ks: Seq<int>|
                    #[trigger] wwalk_from_to(gv, p, ks, s, u as int) && weight(gv, p, ks) == du;
                let p2 = p.push(v as int);
                let ks2 = ks.push(i as int);
                // WHY: weight unfolds through drop_last on both sequences.
                assert(p2.drop_last() =~= p);
                assert(ks2.drop_last() =~= ks);
                assert(wwalk_from_to(gv, p2, ks2, s, v as int));
            }
            dist.set(v, nd);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each round settles the unsettled vertex u of least finite dist (select_min, R2): nothing
    relaxed later can go below dist[u], so settled distances never change (ordered), and every
    finite dist grows by at most 1_000_000 per round (bounded). The edge clause then holds for
    every settled vertex (tight), and at the break every finite vertex is settled (R6).
H2. lemma_potential: R1's induction on drop_last of p and ks, plus the last edge's term. relax:
    restate its `requires` as invariants over the current dist plus dist[u] == du and "u's edges
    so far are tight"; on an update, R4's choose and R5's extension (W1 does both in a loop).
    dijkstra: a `loop` with a ghost Set (R7) and an `ensures` that holds at the break (R6); after
    it, two assert foralls (R8), one of them firing done[u] (R9).
H3. lemma_potential: if ks.len() > 0 { let i: int = ks.len() - 1;
      lemma_potential(g, d, s, p.drop_last(), ks.drop_last(), p[i]); assert(g[p[i]][ks[i]].0 == p[i + 1]); }
    select_min: best = n, bd = u64::MAX; for i in 0..n with invariant n == dist.len(), n == done.len(),
      best <= n, best == n ==> bd == u64::MAX, best < n ==> !done[best as int] && dist[best as int] == bd
      && bd != u64::MAX, forall|y: int| 0 <= y < i && !#[trigger] done[y] ==> bd <= dist[y];
      body: if !done[i] && dist[i] < bd { best = i; bd = dist[i]; }
    relax: du = dist[u]; ghost gv = g.deep_view(); for i in 0..g[u].len() with invariant gv ==
      g.deep_view(), the `requires` with dist for old(dist), dist[u as int] == du, and
      forall|k: int| 0 <= k < i ==> dist[(#[trigger] gv[u as int][k]).0 as int] != u64::MAX
        && dist[gv[u as int][k].0 as int] <= du + gv[u as int][k].1;
      body: let (v, w) = g[u][i]; assert(gv[u as int][i as int] == (v, w)); let nd = du + w;
      if nd < dist[v] { proof { let (p, ks) = choose|p: Seq<int>, ks: Seq<int>|
        #[trigger] wwalk_from_to(gv, p, ks, s, u as int) && weight(gv, p, ks) == du;
        assert(p.push(v as int).drop_last() =~= p); assert(ks.push(i as int).drop_last() =~= ks);
        assert(wwalk_from_to(gv, p.push(v as int), ks.push(i as int), s, v as int)); } dist.set(v, nd); }
    dijkstra: dist = vec![u64::MAX; n]; done = vec![false; n]; dist.set(s, 0);
      assert(wwalk_from_to(g.deep_view(), seq![s as int], Seq::<int>::empty(), s as int, s as int));
      let ghost mut settled: Set<int> = Set::empty(); loop with invariant the `requires`, lengths,
      dist[s as int] == 0, forall|x: int| 0 <= x < n ==> (#[trigger] done[x] <==> settled.contains(x)),
      settled.subset_of(set_int_range(0, n as int)), walks_ok(g.deep_view(), s as int, dist@),
      bounded(dist@, settled.len() as int), ordered(dist@, done@),
      forall|x: int| 0 <= x < n && #[trigger] done[x] ==> tight(g.deep_view(), dist@, x);
      ensures forall|y: int| 0 <= y < n && !#[trigger] done[y] ==> dist[y] == u64::MAX;
      decreases n - settled.len(); body: u = select_min(..); if u == n { break; }
      lemma_len_subset(settled.insert(u as int), set_int_range(0, n as int)); done.set(u, true);
      settled = settled.insert(u as int); relax(g, &mut dist, &done, u, Ghost(s as int),
      Ghost(settled.len() as int)). After: assert forall over (u, k) .. by { assert(done[u]);
      assert(tight(gv, dist@, u)); } and assert forall over (p, ks, t) .. by { lemma_potential(..); }
*/
