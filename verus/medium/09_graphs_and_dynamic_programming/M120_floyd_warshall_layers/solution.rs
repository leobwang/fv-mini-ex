// M120 | All-pairs shortest paths (Floyd-Warshall) | 15-20 min | Floyd-Warshall, three-index recurrence, matrix rebuilt per round, saturating_add, loop_isolation(false), row-length trigger, nested loops
// GOAL
//   d0 is an n x n distance matrix (n = d0.len(), every row of length n): d0[u][v] is the weight
//   of the edge u -> v, and INF = u64::MAX means "no edge". plus_inf(a, b) adds two distances,
//   with INF when either is INF or the sum reaches INF; min2 is the smaller of two. fw(d0, k, u, v)
//   is the Floyd-Warshall recurrence: round 0 is d0[u][v], and round k is the better of round
//   k-1's u -> v and round k-1's u -> k-1 -> v (that it is the weight of a shortest walk whose
//   inner vertices are all below k is stated in words only). Return d with n rows of length n
//   and d[u][v] == fw(d0.deep_view(), n, u, v), computed round by round, each round a fresh
//   matrix built from the previous one. d0.deep_view() is d0 as a Seq<Seq<u64>>.
//
// GUIDE
//   Entries R1–R5 and W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.
//   To try a checkpoint, edit problem.rs in place and restore it.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn plus_inf(a: u64, b: u64) -> u64 {
    if a == u64::MAX || b == u64::MAX || a + b >= u64::MAX { u64::MAX } else { (a + b) as u64 }
}

spec fn min2(a: u64, b: u64) -> u64 {
    if a <= b { a } else { b }
}

spec fn fw(d0: Seq<Seq<u64>>, k: int, u: int, v: int) -> u64
    decreases k,
{
    if k <= 0 {
        d0[u][v]
    } else {
        min2(fw(d0, k - 1, u, v), plus_inf(fw(d0, k - 1, u, k - 1), fw(d0, k - 1, k - 1, v)))
    }
}
// END SPEC

/* SKELETON · floyd_warshall
  1. Put #[verifier::loop_isolation(false)] above `fn floyd_warshall` (below this comment, above
     BEGIN SPEC). The two inner loops then know what the loops around them know about d, which
     they only read: nothing to restate.                                                      R1
  2. n = d0.len() and d = d0.clone(): round 0 is d0 itself (R2). Then the round loop
     for k in 0..n, with three invariants (x, y range over rows and columns; k is the round):
       d.len() == n
       every row has length n:  forall|x: int| 0 <= x < n ==> #[trigger] d[x]@.len() == n     R3
       every entry is round k:  forall|x: int, y: int| … ==> #[trigger] d[x][y] == fw(…)      R4
  3. Round body: a fresh matrix nd = Vec::new(), filled by for u in 0..n. Each pass builds one
     row (Vec::new(), filled by for v in 0..n) and pushes it onto nd; after the u loop, d = nd.
     The u loop keeps nd's length, its rows' lengths and its entries (all at round k + 1); the
     v loop keeps the row's length and its entries so far.                                 R4 W1
  4. Innermost body: via = d[u][k] plus d[k][v] with saturating_add (that is plus_inf),
     c = d[u][v], and push the smaller. fw at round k + 1 unfolds one level by itself.        R5
  5. After the round loop its invariants at k = n are the postconditions: return d.
  Checkpoints. Without step 1: "precondition not satisfied" at the reads d[u] and d[u][k] (the
  inner loops no longer know d's rows). With the row-length trigger on d[x].len() instead of
  d[x]@: "precondition not satisfied" at d[u][k] and d[k][v]. Without the u loop's row-length
  invariant: "invariant not satisfied at end of loop body" on the round loop's row-length
  invariant. Without the v loop's entries invariant: the same on the u loop's entries
  invariant. With d[u][k] + d[k][v] instead of saturating_add: "possible arithmetic
  underflow/overflow".
*/
#[verifier::loop_isolation(false)]
// BEGIN SPEC
fn floyd_warshall(d0: &Vec<Vec<u64>>) -> (d: Vec<Vec<u64>>)
    requires
        forall|u: int| 0 <= u < d0.len() ==> #[trigger] d0[u].len() == d0.len(),
    ensures
        d.len() == d0.len(),
        forall|u: int| 0 <= u < d0.len() ==> #[trigger] d[u].len() == d0.len(),
        forall|u: int, v: int| 0 <= u < d0.len() && 0 <= v < d0.len()
            ==> #[trigger] d[u][v] == fw(d0.deep_view(), d0.len() as int, u, v),
// END SPEC
{
    let n = d0.len();
    let mut d: Vec<Vec<u64>> = d0.clone();
    for k in 0..n
        invariant
            d.len() == n,
            // WHY: trigger on the row d[x]@, the term the exec read d[u][k] produces;
            // a trigger on d[x].len() never fires there.
            forall|x: int| 0 <= x < n ==> #[trigger] d[x]@.len() == n,
            forall|x: int, y: int| 0 <= x < n && 0 <= y < n ==> #[trigger] d[x][y] == fw(d0.deep_view(), k as int, x, y),
    {
        let mut nd: Vec<Vec<u64>> = Vec::new();
        for u in 0..n
            invariant
                nd.len() == u,
                forall|x: int| 0 <= x < u ==> #[trigger] nd[x]@.len() == n,
                forall|x: int, y: int| 0 <= x < u && 0 <= y < n ==> #[trigger] nd[x][y] == fw(d0.deep_view(), k + 1, x, y),
        {
            let mut row: Vec<u64> = Vec::new();
            for v in 0..n
                invariant
                    row.len() == v,
                    forall|y: int| 0 <= y < v ==> #[trigger] row[y] == fw(d0.deep_view(), k + 1, u as int, y),
            {
                // WHY: d[u][k] + d[k][v] can overflow (INF + anything); saturating_add stops at
                // u64::MAX, which is exactly plus_inf.
                let via = d[u][k].saturating_add(d[k][v]);
                let c = d[u][v];
                if via < c {
                    row.push(via);
                } else {
                    row.push(c);
                }
            }
            nd.push(row);
        }
        d = nd;
    }
    d
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three loops: rounds k, rows u, columns v. Round k + 1 is a fresh matrix built from round k
    (R4, W1), starting from a clone of d0 (R2); loop_isolation(false) on the fn (R1) spares you
    restating d's invariants in the two inner loops.
H2. Round loop: d.len() == n, rows of length n with the trigger on d[x]@ (R3), entries ==
    fw(d0.deep_view(), k, x, y). u loop: the same three for nd, with u for the row count and
    k + 1 for k. v loop: row.len() == v and row[y] == fw(…, k + 1, u, y) for y < v. The new
    entry is the smaller of d[u][v] and d[u][k].saturating_add(d[k][v]) (R5).
H3. round: invariant d.len() == n,
        forall|x: int| 0 <= x < n ==> #[trigger] d[x]@.len() == n,
        forall|x: int, y: int| 0 <= x < n && 0 <= y < n ==> #[trigger] d[x][y] == fw(d0.deep_view(), k as int, x, y),
    u loop: invariant nd.len() == u, forall|x: int| 0 <= x < u ==> #[trigger] nd[x]@.len() == n,
        forall|x: int, y: int| 0 <= x < u && 0 <= y < n ==> #[trigger] nd[x][y] == fw(d0.deep_view(), k + 1, x, y),
    v loop: invariant row.len() == v,
        forall|y: int| 0 <= y < v ==> #[trigger] row[y] == fw(d0.deep_view(), k + 1, u as int, y),
    body: let via = d[u][k].saturating_add(d[k][v]); let c = d[u][v];
          if via < c { row.push(via); } else { row.push(c); }
*/
