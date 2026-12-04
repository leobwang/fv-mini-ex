// H040 | BFS shortest distances | 60-90 min | BFS, FIFO queue, ghost state, set cardinality, ghost position index, layered invariant, witnesses, walk induction, forall statement, {:isolate_assertions} [R26]
// GOAL
//   A digraph on the vertices 0..n-1, n = |g|, is an adjacency list g: g[u] lists the targets of
//   u's edges, and ValidGraph(g) says every target is < n. A walk p is a nonempty sequence of
//   vertices, each a successor of the one before (IsWalk); it has |p| - 1 edges, and
//   WalkFromTo(g, p, s, v) says it runs from s to v. Run a breadth-first search from the source
//   s and return a fresh array dist: dist[v] is the fewest edges on any walk from s to v (so
//   dist[s] == 0), and dist[v] == -1 when no walk from s reaches v. The spec states both halves:
//   every dist[v] >= 0 is the length of some walk from s to v (a witness), and every walk from s
//   to v has at least dist[v] edges, with dist[v] >= 0 (a bound). Together with dist[v] >= -1,
//   the two halves pin dist[v] to the distance, and to -1 exactly when v is unreachable. BFS
//   carries {:isolate_assertions}: Dafny proves each assertion and invariant on its own, so
//   each proof stays small and the long invariant list verifies with a wide margin.
//
// GUIDE
//   Entries R1–R4 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · BFS
  Work on sequences and copy into the array dist at the end: the labels d: seq<int>, where
  d[v] == -1 until v is discovered, and the queue q: seq<nat>, where q[head..] waits and
  q[..head] is done. A vertex enters q once, when it is discovered: its label goes from -1 to
  a value >= 0. (With two arrays instead, every fact about d[q[k]] reads through two heap
  updates, and whether the proof fits the resource limit depends on the solver's seed: Traps.)
  1. d := seq(|g|, _ => -1)[s := 0]; q := [s]; head := 0. Three ghost variables: D, the set of
     discovered vertices; pos, where pos[v] is v's place in q; P, where P[v] is a walk from s
     to v once v is discovered (start with seq(|g|, x => [x]): at first only P[s] == [s]
     matters).                                                                          R2, R3
  2. The outer loop `while head < |q|`. The body appends to q, so its end moves: write
     `decreases |g| - head`, kept >= 0 by the invariant |q| <= |g|.                          R1
  3. Outer invariants, by role. A vertex x is guarded by 0 <= x < |g| (and by d[x] >= 0 where
     it must be discovered), a queue place k by 0 <= k < |q|. The two whose shape matters are
     written out.
       bounds:     0 <= head <= |q| <= |g|; d, pos and P have length |g|
       labels:     every d[x] >= -1, and d[s] == 0
       counting:   D's members are < |g|; x is in D exactly when d[x] >= 0; |D| == |q|      R2
       the queue:  every q[k] is < |g| with d[q[k]] >= 0 (in the body, with q[head] == u, this
                   gives d[u] >= 0); every discovered x has pos[x] < |q| and q[pos[x]] == x  R3
       layers:     d never decreases along q, stated for every pair of places, not only
                   neighbours: forall k1, k2 :: 0 <= k1 <= k2 < |q| ==> d[q[k1]] <= d[q[k2]].
                   In this form the append (step 5) and the head move (step 6) keep it with no
                   assert. And the layer bound, under the guard head < |q| ==> (Traps):
                   no discovered x has d[x] > d[q[head]] + 1.
       done:       forall x, w :: 0 <= x < |g| && d[x] >= 0 && pos[x] < head && w in g[x] ==>
                     0 <= d[w] <= d[x] + 1                                                    R3
       witnesses:  every discovered x has WalkFromTo(g, P[x], s, x) and |P[x]| - 1 == d[x]
  4. Body: u := q[head], then an inner loop `for i := 0 to |g[u]|` with v := g[u][i]. It
     assigns d, q and the ghosts, so it restates every outer invariant (M068), with the bound
     written `head < |q| <= |g|` and the layer bound with d[u] for d[q[head]], plus
     q[head] == u and "the edges scanned so far": every w in g[u][..i] has
     0 <= d[w] <= d[u] + 1. At i == |g[u]| that is all of g[u], with no assert (an `in` fact
     over a prefix carries over).                                                             R3
  5. If d[v] < 0, v is new: call CardBelow on D + {v}, so |q| + 1 <= |g| and the bound
     |q| <= |g| survives the append (R2). Then d[v] gets d[u] + 1, pos[v] gets |q|, v is
     appended to q, v joins D, and P[v] becomes P[u] + [v] (M070's append: the verifier sees
     that it is a walk from s to v with no step). If v was discovered before, nothing changes:
     the layer bound already gives d[v] <= d[u] + 1.                                     R2, W1
  6. head := head + 1. The layer bound moves to the new head because d never decreases along
     q. The "done" invariant gains u, from the inner invariant at i == |g[u]| and
     q[pos[u]] == u (R3).                                                                     W1
  7. After the loop head == |q|, so every discovered vertex is done: along every edge out of a
     labelled vertex the label grows by at most one. Copy the labels with
     dist := new int[|g|](x requires 0 <= x < |g| => d[x]) (E092's lambda with a requires);
     then dist[v] == d[v] is known, and the witness postcondition follows from the witnesses
     invariant with no assert (it names P[v]). LowerBound turns "done" into the bound for every
     walk. Call it on d for every v and p with a forall statement.                        R4, W2
  The milestones: CardBelow (step 5) and LowerBound (step 7). In guide.dfy, W1 is steps 1-6
  on halving numbers, without labels, and W2 is step 7.
  Checkpoints, measured on the solution, whose invariants are those of steps 3-4 with the
  guards of step 3. Without the CardBelow call: one error, "this invariant could not be proved
  to be maintained by the loop", on the inner bound `head < |q| <= |g|`. Without the decreases
  clause: "cannot prove termination; try supplying a decreases clause for the loop", at the
  while. Without the inner "edges scanned so far" invariant: one error, "this invariant could
  not be proved to be maintained by the loop", on the outer "done" invariant. Without the
  LowerBound call: two errors, "possible violation of postcondition of forall statement", one
  per side of 0 <= dist[v] <= |p| - 1.
*/

// BEGIN SPEC
ghost predicate ValidGraph(g: seq<seq<nat>>) {
  forall u, i :: 0 <= u < |g| && 0 <= i < |g[u]| ==> g[u][i] < |g|
}

ghost predicate IsWalk(g: seq<seq<nat>>, p: seq<nat>) {
  |p| >= 1 && (forall i :: 0 <= i < |p| ==> p[i] < |g|) &&
  (forall i :: 0 <= i < |p| - 1 ==> p[i + 1] in g[p[i]])
}

ghost predicate WalkFromTo(g: seq<seq<nat>>, p: seq<nat>, s: nat, t: nat) {
  IsWalk(g, p) && p[0] == s && p[|p| - 1] == t
}

method {:isolate_assertions} BFS(g: seq<seq<nat>>, s: nat) returns (dist: array<int>)
  requires ValidGraph(g) && s < |g|
  ensures fresh(dist) && dist.Length == |g|
  ensures dist[s] == 0
  ensures forall v :: 0 <= v < |g| ==> dist[v] >= -1
  ensures forall v :: 0 <= v < |g| && dist[v] >= 0 ==>
            exists p :: WalkFromTo(g, p, s, v) && |p| - 1 == dist[v]
  ensures forall v, p :: 0 <= v < |g| && WalkFromTo(g, p, s, v) ==> 0 <= dist[v] <= |p| - 1
// END SPEC
{
  var d: seq<int> := seq(|g|, _ => -1)[s := 0];
  var q: seq<nat> := [s];
  var head := 0;
  ghost var D: set<nat> := {s};
  ghost var pos: seq<nat> := seq(|g|, _ => 0);
  ghost var P: seq<seq<nat>> := seq(|g|, x => [x]);
  while head < |q|
    invariant 0 <= head <= |q| <= |g|
    invariant |d| == |g| && |pos| == |g| && |P| == |g|
    invariant d[s] == 0
    invariant forall x :: 0 <= x < |g| ==> d[x] >= -1
    invariant forall x :: x in D ==> x < |g|
    invariant forall x :: 0 <= x < |g| ==> (x in D <==> d[x] >= 0)
    invariant |D| == |q|
    invariant forall k :: 0 <= k < |q| ==> q[k] < |g| && d[q[k]] >= 0
    invariant forall x :: 0 <= x < |g| && d[x] >= 0 ==> pos[x] < |q| && q[pos[x]] == x
    invariant forall k1, k2 :: 0 <= k1 <= k2 < |q| ==> d[q[k1]] <= d[q[k2]]
    // WHY: the guard keeps q[head] in range: after the last pass head == |q|.
    invariant head < |q| ==> forall x :: 0 <= x < |g| && d[x] >= 0 ==> d[x] <= d[q[head]] + 1
    invariant forall x, w :: 0 <= x < |g| && d[x] >= 0 && pos[x] < head && w in g[x] ==>
                0 <= d[w] <= d[x] + 1
    invariant forall x :: 0 <= x < |g| && d[x] >= 0 ==> WalkFromTo(g, P[x], s, x) && |P[x]| - 1 == d[x]
    // WHY: q grows inside the loop, so the guessed measure |q| - head does not decrease.
    decreases |g| - head
  {
    var u := q[head];
    for i := 0 to |g[u]|
      invariant head < |q| <= |g|
      invariant |d| == |g| && |pos| == |g| && |P| == |g|
      invariant d[s] == 0
      invariant forall x :: 0 <= x < |g| ==> d[x] >= -1
      invariant forall x :: x in D ==> x < |g|
      invariant forall x :: 0 <= x < |g| ==> (x in D <==> d[x] >= 0)
      invariant |D| == |q|
      invariant forall k :: 0 <= k < |q| ==> q[k] < |g| && d[q[k]] >= 0
      invariant forall x :: 0 <= x < |g| && d[x] >= 0 ==> pos[x] < |q| && q[pos[x]] == x
      invariant forall k1, k2 :: 0 <= k1 <= k2 < |q| ==> d[q[k1]] <= d[q[k2]]
      invariant q[head] == u
      invariant forall x :: 0 <= x < |g| && d[x] >= 0 ==> d[x] <= d[u] + 1
      invariant forall x, w :: 0 <= x < |g| && d[x] >= 0 && pos[x] < head && w in g[x] ==>
                  0 <= d[w] <= d[x] + 1
      invariant forall w :: w in g[u][..i] ==> 0 <= d[w] <= d[u] + 1
      invariant forall x :: 0 <= x < |g| && d[x] >= 0 ==> WalkFromTo(g, P[x], s, x) && |P[x]| - 1 == d[x]
    {
      var v := g[u][i];
      if d[v] < 0 {
        // WHY: |D + {v}| == |q| + 1 <= |g|, so |q| <= |g| still holds after the append.
        CardBelow(D + {v}, |g|);
        d := d[v := d[u] + 1];
        pos := pos[v := |q|];
        q := q + [v];
        D := D + {v};
        P := P[v := P[u] + [v]];
      }
    }
    head := head + 1;
  }
  // WHY: the lambda reads d[x], so it needs the range of x; then dist[x] == d[x] is known.
  dist := new int[|g|](x requires 0 <= x < |g| => d[x]);
  forall v, p | 0 <= v < |g| && WalkFromTo(g, p, s, v)
    ensures 0 <= dist[v] <= |p| - 1
  {
    LowerBound(g, d, s, p);
  }
}

// MILESTONE (optional: change or delete)
// A set of naturals that are all below n has at most n members (M072's CardBelow, reused).
// Induction on n: when n > 0, remove the top value n - 1 from S and apply the lemma to the rest
// with the cap n - 1; n == 0 needs no step. Called on D + {v} just before v is appended, it
// gives |q| + 1 <= n, so |q| <= n survives the append.
lemma CardBelow(S: set<nat>, n: nat)
  requires forall x :: x in S ==> x < n
  ensures |S| <= n
{
  if n > 0 { CardBelow(S - {n - 1}, n - 1); }
}

// MILESTONE (optional: change or delete)
// Labels d with d[s] == 0 that grow by at most one along every edge out of a labelled vertex
// bound every walk from s: its last vertex is labelled, with at most |p| - 1. Induction on the
// walk, dropping its last vertex (M070's LowerBound).
lemma LowerBound(g: seq<seq<nat>>, d: seq<int>, s: nat, p: seq<nat>)
  requires ValidGraph(g) && |d| == |g| && s < |g| && d[s] == 0
  requires forall x, w :: 0 <= x < |g| && w in g[x] && d[x] >= 0 ==> 0 <= d[w] <= d[x] + 1
  requires IsWalk(g, p) && p[0] == s
  ensures 0 <= d[p[|p| - 1]] <= |p| - 1
  decreases |p|
{
  if |p| > 1 {
    LowerBound(g, d, s, p[..|p| - 1]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. BFS keeps a queue of discovered vertices; each enters once, when its label goes from -1 to
    d[u] + 1 (W1 is the same queue on numbers). Keep the labels d and the queue q as sequences
    and copy d into dist at the end. Count the queue with a ghost set (R2), find a vertex's
    place in it with pos (R3), and keep a ghost walk P[v] for every label (the witnesses). The
    bound over all walks comes last, from LowerBound and a forall (R4, W2).
H2. Why the labels are shortest: the queue is layered. Labels never decrease along q, and none
    is above d[q[head]] + 1. So when u is handled, a neighbour labelled earlier has a label
    <= d[u] + 1, and a new one gets exactly d[u] + 1: u becomes "done" (pos[u] < head).
    At the end every labelled vertex is done, which is LowerBound's second requires.
H3. invariant 0 <= head <= |q| <= |g|        invariant |d| == |g| && |pos| == |g| && |P| == |g|
    invariant d[s] == 0                      invariant forall x :: 0 <= x < |g| ==> d[x] >= -1
    invariant forall x :: x in D ==> x < |g|        invariant |D| == |q|
    invariant forall x :: 0 <= x < |g| ==> (x in D <==> d[x] >= 0)
    invariant forall k :: 0 <= k < |q| ==> q[k] < |g| && d[q[k]] >= 0
    invariant forall x :: 0 <= x < |g| && d[x] >= 0 ==> pos[x] < |q| && q[pos[x]] == x
    invariant forall k1, k2 :: 0 <= k1 <= k2 < |q| ==> d[q[k1]] <= d[q[k2]]
    invariant head < |q| ==> forall x :: 0 <= x < |g| && d[x] >= 0 ==> d[x] <= d[q[head]] + 1
    invariant forall x, w :: 0 <= x < |g| && d[x] >= 0 && pos[x] < head && w in g[x] ==>
                0 <= d[w] <= d[x] + 1
    invariant forall x :: 0 <= x < |g| && d[x] >= 0 ==> WalkFromTo(g, P[x], s, x) && |P[x]| - 1 == d[x]
    Inner loop: the same with head < |q| <= |g|, plus  invariant q[head] == u
    invariant forall x :: 0 <= x < |g| && d[x] >= 0 ==> d[x] <= d[u] + 1
    invariant forall w :: w in g[u][..i] ==> 0 <= d[w] <= d[u] + 1
*/
