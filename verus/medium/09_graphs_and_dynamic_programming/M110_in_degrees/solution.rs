// M110 | In-degree of every vertex | 15-20 min | adjacency lists, nested loops, deep_view bridge, per-bucket invariant, nested recursive count specs, two-level overflow bound
// GOAL
//   A directed graph on the vertices 0..n-1 (n = g.len()) comes as adjacency lists: row g[u] lists
//   the target of every edge leaving u (repeats and self-loops allowed). g.deep_view() is g as a
//   Seq<Seq<usize>>, and wf(g.deep_view()) says every entry of every row is a vertex (< n).
//   Return d with d.len() == n and d[v] == indeg(g.deep_view(), v), the in-degree of v: the
//   number of edges u -> v, repeats counted. count(s, v) is how often v occurs in the sequence s,
//   in_upto(g, u, v) adds up count(g[x], v) over the rows x < u, and indeg(g, v) = in_upto(g, n, v).
//   The bounds n <= 1_000_000 and g[u].len() <= 1_000_000 make every in-degree fit in u64.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · in_degrees
  1. All buckets 0: d = vec![0u64; g.len()]. Two loops: for u in 0..g.len(), and inside it
     for k in 0..g[u].len(). The inner body reads v = g[u][k] and adds 1 to bucket v with
     d.set(v, d[v] + 1): only bucket v changes.                                                 R1
  2. Outer invariants, four kinds:
       the three `requires`, restated                     loop isolation
       d.len() == g.len()                                 set keeps the length                  R1
       every bucket counts the rows done so far:
         forall|x: int| 0 <= x < g.len() ==> d[x] == in_upto(…, u as int, x)                    W2
       every bucket is at most u * 1_000_000              so d[v] + 1 cannot overflow           R6
  3. Inner invariants, the same four kinds one level down. The inner loop sees nothing of the
     outer one, so restate u < g.len() <= 1_000_000, row u's length bound and wf (R2); then
     d's length; every bucket is in_upto(…, u as int, x) plus the count of x in the first k
     entries of row u, g.deep_view()[u as int].subrange(0, k as int) (W1); and every bucket is
     at most u * 1_000_000 + k (R6).                                                      R2 W1 R6
  4. Inner body, before the set: the bridge assert for v = g[u][k], so wf gives v < d.len()
     (R3); then unfold count one entry (R4).                                                 R3 R4
  5. After the inner loop: the full-length prefix of row u is row u (R5). in_upto at u + 1
     then unfolds by itself (W2).                                                            R5 W2
  Checkpoints. Without the bridge of step 4: "precondition not satisfied" at d[v] and "possible
  arithmetic underflow/overflow" on d[v] + 1. Without the unfold of step 4: "invariant not
  satisfied at end of loop body" on the inner counts invariant. Without step 5: "invariant not
  satisfied at end of loop body" on the outer counts invariant. Without the restated
  u < g.len() of step 3: "precondition not satisfied" at g[u][k] and "assertion failed" on the
  bridge. Without the inner bound of step 3: "possible arithmetic underflow/overflow" on
  d[v] + 1, and the outer bound is "not satisfied at end of loop body". Without a restated
  `requires` or the bound of step 2: "invariant not satisfied before loop" on its copy in the
  inner loop.
*/
// BEGIN SPEC
spec fn wf(g: Seq<Seq<usize>>) -> bool {
    forall|u: int, k: int| 0 <= u < g.len() && 0 <= k < g[u].len() ==> #[trigger] g[u][k] < g.len()
}

spec fn count(s: Seq<usize>, v: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        count(s.drop_last(), v) + if s.last() == v { 1nat } else { 0nat }
    }
}

spec fn in_upto(g: Seq<Seq<usize>>, u: int, v: int) -> nat
    decreases u,
{
    if u <= 0 { 0 } else { in_upto(g, u - 1, v) + count(g[u - 1], v) }
}

spec fn indeg(g: Seq<Seq<usize>>, v: int) -> nat {
    in_upto(g, g.len() as int, v)
}

fn in_degrees(g: &Vec<Vec<usize>>) -> (d: Vec<u64>)
    requires
        wf(g.deep_view()),
        g.len() <= 1_000_000,
        forall|u: int| 0 <= u < g.len() ==> #[trigger] g[u].len() <= 1_000_000,
    ensures
        d.len() == g.len(),
        forall|v: int| 0 <= v < g.len() ==> #[trigger] d[v] == indeg(g.deep_view(), v),
// END SPEC
{
    let mut d: Vec<u64> = vec![0u64; g.len()];
    for u in 0..g.len()
        invariant
            g.len() <= 1_000_000,
            wf(g.deep_view()),
            forall|j: int| 0 <= j < g.len() ==> #[trigger] g[j].len() <= 1_000_000,
            d.len() == g.len(),
            forall|x: int| 0 <= x < g.len() ==> #[trigger] d[x] == in_upto(g.deep_view(), u as int, x),
            forall|x: int| 0 <= x < g.len() ==> #[trigger] d[x] <= u * 1_000_000,
    {
        for k in 0..g[u].len()
            invariant
                u < g.len() <= 1_000_000,
                g[u as int].len() <= 1_000_000,
                wf(g.deep_view()),
                d.len() == g.len(),
                forall|x: int| 0 <= x < g.len() ==> #[trigger] d[x] == in_upto(g.deep_view(), u as int, x)
                    + count(g.deep_view()[u as int].subrange(0, k as int), x),
                forall|x: int| 0 <= x < g.len() ==> #[trigger] d[x] <= u * 1_000_000 + k,
        {
            let v = g[u][k];
            // WHY: the exec read is g@[u]@[k]; only the deep_view term fires wf (so v < d.len()).
            assert(g.deep_view()[u as int][k as int] == v);
            // WHY: count peels the LAST entry; without this it does not unfold on the longer prefix.
            assert(g.deep_view()[u as int].subrange(0, k + 1).drop_last() =~= g.deep_view()[u as int].subrange(0, k as int));
            d.set(v, d[v] + 1);
        }
        assert(g.deep_view()[u as int].subrange(0, g[u as int].len() as int) =~= g.deep_view()[u as int]);
    }
    d
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two nested loops. The inner one is W1's histogram run over row u, on top of the counts of
    the rows before it; the outer one moves to the next row like W2. Read each entry through the
    bridge assert (R3) so wf says it is a vertex.
H2. Restate what each loop needs in ITS invariant: the `requires` in the outer loop, and
    u < g.len(), row u's bound and wf in the inner one (R2). Both loops keep d.len() == g.len(),
    a counts invariant over every bucket x (outer: in_upto of the rows done; inner: plus the
    count of x in the scanned prefix of row u) and a bound (R6). Inner body: bridge (R3), then
    the drop_last =~= unfold (R4). After the inner loop: the full row prefix =~= row u (R5).
H3. outer invariant g.len() <= 1_000_000, wf(g.deep_view()),
        forall|j: int| 0 <= j < g.len() ==> #[trigger] g[j].len() <= 1_000_000,
        d.len() == g.len(),
        forall|x: int| 0 <= x < g.len() ==> #[trigger] d[x] == in_upto(g.deep_view(), u as int, x),
        forall|x: int| 0 <= x < g.len() ==> #[trigger] d[x] <= u * 1_000_000,
    inner invariant u < g.len() <= 1_000_000, g[u as int].len() <= 1_000_000, wf(g.deep_view()),
        d.len() == g.len(),
        forall|x: int| 0 <= x < g.len() ==> #[trigger] d[x] == in_upto(g.deep_view(), u as int, x)
            + count(g.deep_view()[u as int].subrange(0, k as int), x),
        forall|x: int| 0 <= x < g.len() ==> #[trigger] d[x] <= u * 1_000_000 + k,
    inner body: let v = g[u][k]; assert(g.deep_view()[u as int][k as int] == v);
        assert(g.deep_view()[u as int].subrange(0, k + 1).drop_last()
            =~= g.deep_view()[u as int].subrange(0, k as int));
        d.set(v, d[v] + 1);
    after the inner loop:
        assert(g.deep_view()[u as int].subrange(0, g[u as int].len() as int) =~= g.deep_view()[u as int]);
*/
