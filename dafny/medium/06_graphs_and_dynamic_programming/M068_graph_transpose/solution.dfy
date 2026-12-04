// M068 | Transpose a graph | 15-20 min | adjacency lists, seq of seqs, nested update, nested loops, multiset counts, prefix invariants
// GOAL
//   A digraph on the vertices 0..n-1, n = |g|, is an adjacency list g: g[u] lists the targets of
//   u's edges, one entry per edge (a repeated entry is a parallel edge; self-loops allowed).
//   ValidGraph(g): every listed target is < n. multiset(s)[x] is the number of times x occurs in
//   the list s. Return the transpose h: the same vertices with every edge reversed and every
//   parallel edge kept, so u occurs in h[v] exactly as often as v occurs in g[u]. The order of a
//   row is free.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Transpose
  1. Start h with |g| empty lists: no edge reversed yet.                                      R1
  2. Two loops: for u := 0 to |g| over the vertices, and inside it for i := 0 to |g[u]| over
     u's targets. The inner body takes v := g[u][i] and appends u to the list h[v].          R2
  3. Outer invariants, three facts about h:
       its length is |g| (every h[v] and the update need it);
       a bound: every source listed in h so far is below u. It gives ValidGraph(h) at the end,
       and it says u is listed nowhere yet when row u starts;
       rows 0..u-1 are done: for every x < u, x occurs in h[v] as often as v occurs in g[x].  W1
  4. Inner invariants. The inner loop assigns h, so it forgets every fact about h the outer
     loop knew: restate the length, the bound (now "at most u") and "rows 0..u-1 are done".  R4
     The append keeps "rows 0..u-1 are done" with no assert: it adds u, and every x < u
     differs from u, so the count of x in h[v] stays (R2's second probe; other rows are
     unchanged, its third).                                                                   R2
     One more fact: row u is done up to i, a count over the prefix g[u][..i].            R3, W2
  5. A count over a prefix needs R3's two extensionality asserts: one in the inner body before
     the update (the prefix grows by g[u][i]), one after the inner loop (the full prefix is
     g[u]).                                                                                   R3
  Checkpoints. Without the inner length invariant (R4): five errors, all "index out of range"
  when every inner invariant ranges over v < |g|: at h[v] in the body, on the two counts
  and twice on the bound. With the inner bound over v < |h| instead, the bound has no error, and
  the two counts get "not maintained" besides their index error. Without the outer bound: "a
  postcondition could not be proved" on ValidGraph(h), and "this loop invariant could not be
  proved on entry" on the inner bound and on the row-u count. Without the inner bound: "this
  invariant could not be proved to be maintained by the loop" on the outer bound. Without the
  assert in the inner body: "not maintained" on the row-u count. Without the assert after the
  inner loop: "not maintained" on the outer "rows done" count. With g[u] in place of g[u][..i]:
  "this loop invariant could not be proved on entry" on it.
*/

// BEGIN SPEC
ghost predicate ValidGraph(g: seq<seq<nat>>) {
  forall u, i :: 0 <= u < |g| && 0 <= i < |g[u]| ==> g[u][i] < |g|
}

method Transpose(g: seq<seq<nat>>) returns (h: seq<seq<nat>>)
  requires ValidGraph(g)
  ensures |h| == |g| && ValidGraph(h)
  ensures forall u, v :: 0 <= u < |g| && 0 <= v < |g| ==> multiset(h[v])[u] == multiset(g[u])[v]
// END SPEC
{
  h := seq(|g|, _ => []);
  for u := 0 to |g|
    invariant |h| == |g|
    invariant forall v, j :: 0 <= v < |g| && 0 <= j < |h[v]| ==> h[v][j] < u
    invariant forall x, v :: 0 <= x < u && 0 <= v < |g| ==> multiset(h[v])[x] == multiset(g[x])[v]
  {
    for i := 0 to |g[u]|
      invariant |h| == |g|  // WHY: the inner loop assigns h, so it forgets the outer facts
      invariant forall v, j :: 0 <= v < |g| && 0 <= j < |h[v]| ==> h[v][j] <= u
      invariant forall x, v :: 0 <= x < u && 0 <= v < |g| ==> multiset(h[v])[x] == multiset(g[x])[v]
      invariant forall v :: 0 <= v < |g| ==> multiset(h[v])[u] == multiset(g[u][..i])[v]
    {
      var v := g[u][i];
      assert g[u][..i + 1] == g[u][..i] + [v];  // WHY: multiset of a slice splits only on a written +
      h := h[v := h[v] + [u]];
    }
    assert g[u][..|g[u]|] == g[u];  // WHY: turns the count over the prefix into the count over g[u]
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Build h one edge at a time: for every edge u -> v of g (outer loop over u, inner loop over
    g[u]), append u to h[v] with the update of R2. Start from |g| empty lists (R1).
H2. Both loops keep |h| == |g| and a bound on the sources listed so far (< u outside, <= u inside);
    the inner loop assigns h, so it restates them (R4). The counts: rows x < u are done (W1's
    shape), plus row u up to i (R3's prefix count, W2's two count invariants). R3's two
    extensionality asserts make the prefix counts move.
H3. outer:  invariant forall v, j :: 0 <= v < |g| && 0 <= j < |h[v]| ==> h[v][j] < u
            invariant forall x, v :: 0 <= x < u && 0 <= v < |g| ==> multiset(h[v])[x] == multiset(g[x])[v]
    inner:  the same with h[v][j] <= u, plus
            invariant forall v :: 0 <= v < |g| ==> multiset(h[v])[u] == multiset(g[u][..i])[v]
    body:   var v := g[u][i]; assert g[u][..i + 1] == g[u][..i] + [v]; h := h[v := h[v] + [u]];
    after the inner loop:  assert g[u][..|g[u]|] == g[u];
*/
