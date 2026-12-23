// M115 | Longest path in a DAG, memoized | 15-20 min | top-down recursion, decreases on an exec fn, &mut memo through recursion, Vec<Option<u64>>, lexicographic decreases, bound lemma, graph DP
// GOAL
//   A graph g on the vertices 0 .. n - 1 (n = g.len()) is a list of adjacency lists: g[u] lists
//   the targets of u's edges. forward(g) says every edge u -> v has u < v < n, so g has no cycle.
//   lp(g, u) is the number of edges of a longest walk from u: 0 if u has no edge, else the
//   largest lp(g, v) + 1 over the targets v in g[u]. The frozen spec computes it with
//   lpmax(g, u, k), that maximum over the first k entries of g[u] only. Compute lp(g, u)
//   top-down by recursion, with a memo: memo[x] is None (not computed yet) or Some(lp(g, x));
//   memo_ok says so, and that memo has one entry per vertex. First prove lpmax_bound, which
//   keeps every `+ 1` from overflowing. The `decreases` of longest is yours to write.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have a SKELETON each: the order in which those entries are used.
//   To try a checkpoint, copy this file, edit the copy and run `tools/check-file <copy>`.

use vstd::prelude::*;

verus! {

/* SKELETON · lpmax_bound
  1. Base case k == 0: lpmax(g, u, 0) == 0 < g.len() - u. Put the rest under if k > 0.
  2. Inner step: call the lemma on (u, k - 1), one entry fewer of the same row. The frozen
     measure keeps its first part and lowers its second.                                      R1
  3. Outer step: v = g[u][k - 1] is a vertex with u < v (forward). Call the lemma on
     (v, g[v].len()), the whole row of v. The first part of the measure drops, so the second
     may grow.                                                                                R1
  4. That call is about lpmax(g, v, …). Unfolding lpmax(g, u, k) produced lp(g, v), and that
     call stays folded: mention it, as lp(g, v) == lpmax(g, v, …).                            R2
  Checkpoints. Without step 2, step 3 or step 4: "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
spec fn forward(g: Seq<Seq<usize>>) -> bool {
    forall|u: int, k: int| 0 <= u < g.len() && 0 <= k < g[u].len() ==> u < #[trigger] g[u][k] < g.len()
}

spec fn lp(g: Seq<Seq<usize>>, u: int) -> nat
    decreases g.len() - u, if 0 <= u < g.len() { g[u].len() + 1 } else { 0 },
{
    if 0 <= u < g.len() { lpmax(g, u, g[u].len() as int) } else { 0 }
}

spec fn lpmax(g: Seq<Seq<usize>>, u: int, k: int) -> nat
    decreases g.len() - u, k,
{
    if k <= 0 {
        0
    } else {
        let v = g[u][k - 1] as int;
        let rest = lpmax(g, u, k - 1);
        if u < v < g.len() {
            if lp(g, v) + 1 > rest { lp(g, v) + 1 } else { rest }
        } else {
            rest
        }
    }
}

proof fn lpmax_bound(g: Seq<Seq<usize>>, u: int, k: int)
    requires
        forward(g),
        0 <= u < g.len(),
        0 <= k <= g[u].len(),
    ensures
        lpmax(g, u, k) < g.len() - u,
    decreases g.len() - u, k,
// END SPEC
{
    if k > 0 {
        lpmax_bound(g, u, k - 1);
        let v = g[u][k - 1] as int;
        lpmax_bound(g, v, g[v].len() as int);
        // WHY: lp(g, v) came from unfolding lpmax and stays folded; this line unfolds it.
        assert(lp(g, v) == lpmax(g, v, g[v].len() as int));
    }
}

/* SKELETON · longest
  1. The measure: write `decreases g.len() - u,` between END SPEC and the body's `{`.          R3
  2. Memo hit: if memo[u] is Some(r), return r (memo_ok says r == lp(g, u)). Optional for
     verification: the spec states values, not running time, so this step only makes the
     recursion fast (without it, shared vertices are recomputed). No checkpoint shows it.     R6
  3. Otherwise one loop, for i in 0..g[u].len(), with a running best: u64 (start 0). Body:
     v = g[u][i] and the bridge assert, so forward gives u < v < g.len() (R3); the recursive
     call c = longest(g, v, memo) (R4); lpmax_bound on v's whole row in a proof block, so
     c + 1 cannot overflow (R5); then best becomes c + 1 if that is larger.                    R3 R4 R5
  4. Invariants (4): forward(g.deep_view()) and u < g.len(), restated (loop isolation);
     memo_ok(g.deep_view(), memo@), which the call needs and gives back (R4); and best is
     lpmax of u's first i entries.                                                              R4
  5. After the loop: store Some(best) at memo[u] with memo.set (R6), and return best.          R6
  Checkpoints. Without step 1: "recursive function must have a decreases clause" (nothing else
  is verified). Without the bridge assert: "could not prove termination" and "precondition not
  satisfied" (u < g.len()) at the recursive call. Without the restated forward: the same two at
  the call, on forward(g.deep_view()). Without the restated u < g.len(): "precondition not
  satisfied" at g[u][i] and "assertion failed" on the bridge. Without the lemma call: "possible
  arithmetic underflow/overflow" on c + 1. Without the memo_ok invariant: "precondition not
  satisfied" on memo_ok at the call, and on the index bound at memo.set (memo.len() == g.len()
  came from memo_ok), and "postcondition not satisfied" on final(memo)[u as int] == Some(r).
  Without the best invariant: "postcondition not satisfied" on r == lp(…) and on memo_ok(…).
  Without memo.set: "postcondition not satisfied" on final(memo)[u as int] == Some(r).
*/
// BEGIN SPEC
spec fn memo_ok(g: Seq<Seq<usize>>, m: Seq<Option<u64>>) -> bool {
    &&& m.len() == g.len()
    &&& forall|x: int| 0 <= x < m.len() && #[trigger] m[x] is Some ==> m[x]->0 == lp(g, x)
}

fn longest(g: &Vec<Vec<usize>>, u: usize, memo: &mut Vec<Option<u64>>) -> (r: u64)
    requires
        forward(g.deep_view()),
        u < g.len(),
        memo_ok(g.deep_view(), old(memo)@),
    ensures
        r == lp(g.deep_view(), u as int),
        final(memo)[u as int] == Some(r),
        memo_ok(g.deep_view(), final(memo)@),
// END SPEC
    decreases g.len() - u,
{
    if let Some(r) = memo[u] {
        return r;
    }
    let mut best: u64 = 0;
    for i in 0..g[u].len()
        invariant
            forward(g.deep_view()),
            u < g.len(),
            memo_ok(g.deep_view(), memo@),
            best == lpmax(g.deep_view(), u as int, i as int),
    {
        let v = g[u][i];
        // WHY: the exec read g[u][i] does not fire forward(g.deep_view()); this deep_view term does.
        assert(g.deep_view()[u as int][i as int] == v);
        let c = longest(g, v, memo);
        proof {
            lpmax_bound(g.deep_view(), v as int, g.deep_view()[v as int].len() as int);
        }
        if c + 1 > best {
            best = c + 1;
        }
    }
    memo.set(u, Some(best));
    best
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. lpmax_bound is an induction with two recursive calls, one per recursive call in lpmax (R1).
    longest is the recursion lp itself describes: return the memo entry if there is one, else
    loop over u's row, recurse on each target, keep the maximum, store it (W1, W2).
H2. lpmax_bound: under k > 0, the lemma on (u, k - 1) and on (v, g[v].len()) with
    v = g[u][k - 1], then mention lp(g, v) (R2). longest: decreases g.len() - u (R3); invariants
    forward, u < g.len(), memo_ok(g.deep_view(), memo@) (R4) and best == lpmax of the first i
    entries; in the body the bridge assert (R3) and a proof block calling lpmax_bound on v (R5);
    after the loop memo.set(u, Some(best)) (R6).
H3. lpmax_bound: if k > 0 { lpmax_bound(g, u, k - 1); let v = g[u][k - 1] as int;
        lpmax_bound(g, v, g[v].len() as int); assert(lp(g, v) == lpmax(g, v, g[v].len() as int)); }
    longest:  decreases g.len() - u,
      if let Some(r) = memo[u] { return r; }
      invariant forward(g.deep_view()), u < g.len(), memo_ok(g.deep_view(), memo@),
          best == lpmax(g.deep_view(), u as int, i as int),
      body: let v = g[u][i]; assert(g.deep_view()[u as int][i as int] == v);
          let c = longest(g, v, memo);
          proof { lpmax_bound(g.deep_view(), v as int, g.deep_view()[v as int].len() as int); }
      after: memo.set(u, Some(best)); best
*/
