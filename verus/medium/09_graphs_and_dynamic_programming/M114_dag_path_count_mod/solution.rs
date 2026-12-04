// M114 | Count paths in a DAG, bottom-up | 15-20 min | DP table filled backwards, countdown while loop, nested loops, mutually recursive spec, mod arithmetic, deep_view bridge
// GOAL
//   A graph g on the vertices 0 .. n-1 (n = g.len()) is a list of adjacency lists: g[u] lists the
//   targets of u's edges, with repeats (multi-edges count separately). g.deep_view() is g as a
//   Seq<Seq<usize>>. forward(g) says every edge u -> v has u < v < n, so g has no cycle. For a
//   target vertex t, npaths(g, t, u) is the number of walks from u to t modulo P = 1_000_000_007
//   (modulus()): 1 when u == t, otherwise nsum(g, t, u, g[u].len()), where nsum(g, t, u, k) adds
//   npaths(g, t, v) over the first k entries v of g[u], reducing mod P after every addition (it
//   skips an entry unless u < v < n, which never happens under forward). Return the table c with
//   c.len() == n and c[u] == npaths(g.deep_view(), t, u) for every vertex u. The spec is this
//   recurrence; that it counts walks is a fact stated in words only.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · count_paths
  1. The table and its order: c = vec![0; g.len()] (R1), filled from the last vertex down by a
     countdown loop `while i > 0` with `decreases i`. The body fills the row u = i - 1 and ends
     with i = u. Every edge u -> v has v > u, so c[v] is final before row u reads it.        R1 R2
  2. Invariants of the countdown loop: forward(g.deep_view()) restated (loop isolation),
     i <= g.len(), c.len() == g.len(), and every entry from i up is final:
       forall|x: int| i <= x < g.len() ==> #[trigger] c[x] == npaths(…)                      R2
  3. Row u: if u == t its value is 1. Otherwise fold the row into acc: u64 (start 0) with
     for k in 0..g[u].len(): read v = g[u][k], add c[v], and reduce mod 1_000_000_007 after
     every addition. Then c.set(u, acc).                                                    R5 W2
  4. Invariants of the row loop: acc is nsum of the first k entries of row u, and, restated
     because the inner loop forgets the outer loop's facts too, forward, u < g.len(),
     c.len() == g.len() and "every entry above u is final".                                R3 W2
  5. In the row loop's body, right after reading v: the bridge assert that makes forward fire
     on v, so v > u and v < g.len() are known.                                                R4
  Checkpoints. Without step 5: "possible arithmetic underflow/overflow" and "precondition not
  satisfied" on the line that adds c[v]. Without "every entry above u is final" in step 4:
  "invariant not satisfied at end of loop body" on the acc invariant, and the overflow error.
  Without forward restated in step 4: the same invariant error, and "precondition not
  satisfied" on the line that adds c[v]. Without u < g.len() in step 4: "precondition not
  satisfied" on the read of g[u][k], and "assertion failed" on the bridge. Without the entries
  invariant of step 2: "postcondition not satisfied" on the c[u] clause and "invariant not
  satisfied before loop" on the row loop's entries invariant.
*/
// BEGIN SPEC
spec fn forward(g: Seq<Seq<usize>>) -> bool {
    forall|u: int, k: int| 0 <= u < g.len() && 0 <= k < g[u].len() ==> u < #[trigger] g[u][k] < g.len()
}

spec fn modulus() -> int {
    1_000_000_007
}

spec fn npaths(g: Seq<Seq<usize>>, t: int, u: int) -> int
    decreases g.len() - u, if 0 <= u < g.len() { g[u].len() + 1 } else { 0 },
{
    if u == t {
        1
    } else if 0 <= u < g.len() {
        nsum(g, t, u, g[u].len() as int)
    } else {
        0
    }
}

spec fn nsum(g: Seq<Seq<usize>>, t: int, u: int, k: int) -> int
    decreases g.len() - u, k,
{
    if 0 <= u < g.len() && 0 < k <= g[u].len() {
        let v = g[u][k - 1] as int;
        (nsum(g, t, u, k - 1) + if u < v < g.len() { npaths(g, t, v) } else { 0 }) % modulus()
    } else {
        0
    }
}

fn count_paths(g: &Vec<Vec<usize>>, t: usize) -> (c: Vec<u64>)
    requires
        forward(g.deep_view()),
        t < g.len(),
    ensures
        c.len() == g.len(),
        forall|u: int| 0 <= u < g.len() ==> #[trigger] c[u] == npaths(g.deep_view(), t as int, u),
// END SPEC
{
    let mut c: Vec<u64> = vec![0; g.len()];
    let mut i: usize = g.len();
    while i > 0
        invariant
            forward(g.deep_view()),
            i <= g.len(),
            c.len() == g.len(),
            forall|x: int| i <= x < g.len() ==> #[trigger] c[x] == npaths(g.deep_view(), t as int, x),
        decreases i,
    {
        let u = i - 1;
        let mut acc: u64 = 0;
        if u == t {
            acc = 1;
        } else {
            for k in 0..g[u].len()
                invariant
                    forward(g.deep_view()),
                    u < g.len(),
                    c.len() == g.len(),
                    forall|x: int| u < x < g.len() ==> #[trigger] c[x] == npaths(g.deep_view(), t as int, x),
                    acc == nsum(g.deep_view(), t as int, u as int, k as int),
            {
                let v = g[u][k];
                // WHY: the exec read is g@[u]@[k]; forward's trigger is the deep-view term g.deep_view()[u][k].
                assert(g.deep_view()[u as int][k as int] == v);
                acc = (acc + c[v]) % 1_000_000_007;
            }
        }
        c.set(u, acc);
        i = u;
    }
    c
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Fill the table from the last vertex down (W1's countdown), so every c[v] a row needs is already
    final; each row is a fold over its adjacency list, like W2's.
H2. Outer invariants: forward restated, i <= g.len(), c.len() == g.len(), and every entry from i
    up equals npaths (R2). Inner invariants: acc == nsum(…, k) plus everything the inner body needs
    from outside, restated (R3). After reading v = g[u][k], bridge it to g.deep_view() (R4). Reduce
    mod 1_000_000_007 after each addition (R5); acc < P and c[v] < P come from the spec's own `% P`.
H3. let mut c: Vec<u64> = vec![0; g.len()]; let mut i: usize = g.len();
    while i > 0
      invariant forward(g.deep_view()), i <= g.len(), c.len() == g.len(),
        forall|x: int| i <= x < g.len() ==> #[trigger] c[x] == npaths(g.deep_view(), t as int, x),
      decreases i,
    { let u = i - 1; let mut acc: u64 = 0;
      if u == t { acc = 1; } else {
        for k in 0..g[u].len()
          invariant forward(g.deep_view()), u < g.len(), c.len() == g.len(),
            forall|x: int| u < x < g.len() ==> #[trigger] c[x] == npaths(g.deep_view(), t as int, x),
            acc == nsum(g.deep_view(), t as int, u as int, k as int),
        { let v = g[u][k]; assert(g.deep_view()[u as int][k as int] == v);
          acc = (acc + c[v]) % 1_000_000_007; }
      }
      c.set(u, acc); i = u; }
    c
*/
