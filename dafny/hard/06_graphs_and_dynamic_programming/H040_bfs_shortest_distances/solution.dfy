// H040 | BFS shortest distances | 75-120 min | BFS, FIFO queue, ghost state, set cardinality, ghost position index, layered invariant, witnesses, walk induction, forall statement, {:isolate_assertions} [R26]
// GOAL
//   A digraph on the vertices 0..n-1, n = |g|, is an adjacency list g: g[u] lists the targets of
//   u's edges, and ValidGraph(g) says every target is < n. A walk p is a nonempty sequence of
//   vertices, each a successor of the one before (IsWalk); it has |p| - 1 edges, and
//   WalkFromTo(g, p, s, v) says it runs from s to v. Run a breadth-first search from the source
//   s and return a fresh array dist: dist[v] is the fewest edges on any walk from s to v (so
//   dist[s] == 0), and dist[v] == -1 when no walk from s reaches v. The spec states both halves:
//   every dist[v] >= 0 is the length of some walk from s to v (a witness), and every walk from s
//   to v has at least dist[v] edges, with dist[v] >= 0 (a bound). BFS carries
//   {:isolate_assertions}: Dafny proves each assertion and invariant on its own, so the long
//   invariant list stays within the resource limit; errors are reported as usual.
//
// GUIDE
//   Entries R1–R4 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · BFS
  A FIFO queue in an array q of size n: q[head..tail) waits, q[..head) is done. A vertex enters
  the queue once, when it is discovered: its label dist goes from -1 to a value >= 0.
  1. Allocate dist (every entry -1) and q, then put s in: dist[s] := 0; q[0] := s;
     head, tail := 0, 1. Three ghost variables: D, the set of discovered vertices; pos, where
     pos[v] is v's place in q; P, where P[v] is a walk from s to v once v is discovered (start
     with seq(|g|, x => [x]): at first only P[s] == [s] matters).                          R2, R3
  2. The outer loop `while head < tail`. The body appends to q, so tail moves: write
     `decreases |g| - head`, kept >= 0 by the invariant tail <= |g|.                           R1
  3. Outer invariants, by role (the formulas are in H3):
       bounds:     0 <= head <= tail <= |g|; pos and P have length |g|
       labels:     every dist[v] >= -1, and dist[s] == 0
       counting:   D's members are < |g|; v is in D exactly when dist[v] >= 0; |D| == tail   R2
       the queue:  q[..tail) holds discovered vertices; every discovered v sits at q[pos[v]],
                   with pos[v] < tail                                                          R3
       layers:     dist never decreases along q[..tail), and while head < tail no discovered
                   vertex has a label above dist[q[head]] + 1
       done:       every discovered x with pos[x] < head has all its edges x -> w with
                   0 <= dist[w] <= dist[x] + 1                                                 R3
       witnesses:  every discovered v has WalkFromTo(g, P[v], s, v) and |P[v]| - 1 == dist[v]
  4. Body: u := q[head], then an inner loop `for i := 0 to |g[u]|` with v := g[u][i]. It assigns
     dist, q, tail and the ghosts, so it restates every outer invariant (M068), plus: head < tail,
     q[head] == u, the layer bound with dist[u] for dist[q[head]], and "the edges scanned so
     far": every w in g[u][..i] has 0 <= dist[w] <= dist[u] + 1. At i == |g[u]| that is all of
     g[u], with no assert (an `in` fact over a prefix carries over).                            R3
  5. If dist[v] < 0, v is new: call CardBelow on D + {v}, so tail < |g| and q[tail] is in
     range (R2). Assert the new witness, WalkFromTo(g, P[u] + [v], s, v). Then dist[v] gets
     dist[u] + 1, q[tail] gets v, pos[v] gets tail, tail grows by one, v joins D, and P[v]
     becomes P[u] + [v]. If v was discovered before, nothing changes: the layer bound already
     gives dist[v] <= dist[u] + 1.                                                          R2, W1
  6. head := head + 1. The layer bound moves to the new head because dist never decreases along
     q. The "done" invariant gains u, from the inner invariant at i == |g[u]| and
     q[pos[u]] == u (R3).                                                                      W1
  7. After the loop head == tail, so every discovered vertex is done: along every edge out of a
     labelled vertex the label grows by at most one. LowerBound turns that into the bound for
     every walk. Call it for every v and p with a forall statement, on dist[..].           R4, W2
  The milestones: CardBelow (step 5) and LowerBound (step 7). In guide.dfy, W1 is steps 1–6
  on halving numbers, without labels, and W2 is step 7.
  Checkpoints, measured on the solution with the invariants as in H3. Without the CardBelow
  call: one error, "index out of range", at q[tail] := v. Without the decreases clause: "cannot
  prove termination; try supplying a decreases clause for the loop", at the while. Without the
  inner "edges scanned so far" invariant: one error, "this invariant could not be proved to be
  maintained by the loop", on the outer "done" invariant. Without the witness assert:
  "Verification out of resource", pointing at the inner witness invariant. Without the
  LowerBound call: two errors, "possible violation of postcondition of forall statement".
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
  dist := new int[|g|](_ => -1);
  var q := new nat[|g|](_ => 0);
  dist[s] := 0;
  q[0] := s;
  var head, tail := 0, 1;
  ghost var D: set<nat> := {s};
  ghost var pos: seq<nat> := seq(|g|, _ => 0);
  ghost var P: seq<seq<nat>> := seq(|g|, x => [x]);
  while head < tail
    invariant 0 <= head <= tail <= |g|
    invariant |pos| == |g| && |P| == |g|
    invariant dist[s] == 0
    invariant forall x :: 0 <= x < |g| ==> dist[x] >= -1
    invariant forall x :: x in D ==> x < |g|
    invariant forall x :: 0 <= x < |g| ==> (x in D <==> dist[x] >= 0)
    invariant |D| == tail
    invariant forall k :: 0 <= k < tail ==> q[k] < |g| && dist[q[k]] >= 0
    // WHY: a position index instead of `x in q[..tail]`: the existential in `in` costs far more.
    invariant forall x :: 0 <= x < |g| && dist[x] >= 0 ==> pos[x] < tail && q[pos[x]] == x
    invariant forall k1, k2 :: 0 <= k1 <= k2 < tail ==> dist[q[k1]] <= dist[q[k2]]
    invariant head < tail ==> forall x :: 0 <= x < |g| && dist[x] >= 0 ==> dist[x] <= dist[q[head]] + 1
    invariant forall x, w :: 0 <= x < |g| && dist[x] >= 0 && pos[x] < head && w in g[x] ==>
                0 <= dist[w] <= dist[x] + 1
    invariant forall x :: 0 <= x < |g| && dist[x] >= 0 ==> WalkFromTo(g, P[x], s, x) && |P[x]| - 1 == dist[x]
    // WHY: tail grows inside the loop, so the guessed measure tail - head does not decrease.
    decreases |g| - head
  {
    var u := q[head];
    for i := 0 to |g[u]|
      invariant head < tail <= |g|
      invariant |pos| == |g| && |P| == |g|
      invariant dist[s] == 0
      invariant forall x :: 0 <= x < |g| ==> dist[x] >= -1
      invariant forall x :: x in D ==> x < |g|
      invariant forall x :: 0 <= x < |g| ==> (x in D <==> dist[x] >= 0)
      invariant |D| == tail
      invariant forall k :: 0 <= k < tail ==> q[k] < |g| && dist[q[k]] >= 0
      invariant forall x :: 0 <= x < |g| && dist[x] >= 0 ==> pos[x] < tail && q[pos[x]] == x
      invariant forall k1, k2 :: 0 <= k1 <= k2 < tail ==> dist[q[k1]] <= dist[q[k2]]
      invariant q[head] == u
      invariant forall x :: 0 <= x < |g| && dist[x] >= 0 ==> dist[x] <= dist[u] + 1
      invariant forall x, w :: 0 <= x < |g| && dist[x] >= 0 && pos[x] < head && w in g[x] ==>
                  0 <= dist[w] <= dist[x] + 1
      invariant forall w :: w in g[u][..i] ==> 0 <= dist[w] <= dist[u] + 1
      invariant forall x :: 0 <= x < |g| && dist[x] >= 0 ==> WalkFromTo(g, P[x], s, x) && |P[x]| - 1 == dist[x]
    {
      var v := g[u][i];
      if dist[v] < 0 {
        // WHY: |D + {v}| == tail + 1 <= |g|, so q[tail] is in range.
        CardBelow(D + {v}, |g|);
        // WHY: without it the witness invariant runs out of resource.
        assert WalkFromTo(g, P[u] + [v], s, v);
        dist[v] := dist[u] + 1;
        q[tail] := v;
        pos := pos[v := tail];
        tail := tail + 1;
        D := D + {v};
        P := P[v := P[u] + [v]];
      }
    }
    head := head + 1;
  }
  forall v, p | 0 <= v < |g| && WalkFromTo(g, p, s, v)
    ensures 0 <= dist[v] <= |p| - 1
  {
    LowerBound(g, dist[..], s, p);
  }
}

// MILESTONE (optional: change or delete)
// A set of naturals that are all below n has at most n members. This is M072's CardBelow,
// reused (its one-step proof is in M072's H3). Called on D + {v} just before v is appended, it
// gives |D| + 1 <= n, so tail < n.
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
    dist[u] + 1 (W1 is the same queue on numbers). Count the queue with a ghost set (R2), find a
    vertex's place in it with pos (R3), and keep a ghost walk P[v] for every label (the
    witnesses). The bound over all walks comes last, from LowerBound and a forall (R4, W2).
H2. Why the labels are shortest: the queue is layered. Labels never decrease along q, and none
    is above dist[q[head]] + 1. So when u is handled, a neighbour labelled earlier has a label
    <= dist[u] + 1, and a new one gets exactly dist[u] + 1: u becomes "done" (pos[u] < head).
    At the end every labelled vertex is done, which is LowerBound's second requires.
H3. invariant 0 <= head <= tail <= |g|              invariant |pos| == |g| && |P| == |g|
    invariant dist[s] == 0                          invariant forall x :: 0 <= x < |g| ==> dist[x] >= -1
    invariant forall x :: x in D ==> x < |g|        invariant |D| == tail
    invariant forall x :: 0 <= x < |g| ==> (x in D <==> dist[x] >= 0)
    invariant forall k :: 0 <= k < tail ==> q[k] < |g| && dist[q[k]] >= 0
    invariant forall x :: 0 <= x < |g| && dist[x] >= 0 ==> pos[x] < tail && q[pos[x]] == x
    invariant forall k1, k2 :: 0 <= k1 <= k2 < tail ==> dist[q[k1]] <= dist[q[k2]]
    invariant head < tail ==> forall x :: 0 <= x < |g| && dist[x] >= 0 ==> dist[x] <= dist[q[head]] + 1
    invariant forall x, w :: 0 <= x < |g| && dist[x] >= 0 && pos[x] < head && w in g[x] ==>
                0 <= dist[w] <= dist[x] + 1
    invariant forall x :: 0 <= x < |g| && dist[x] >= 0 ==> WalkFromTo(g, P[x], s, x) && |P[x]| - 1 == dist[x]
    Inner loop: the same with head < tail, plus  invariant q[head] == u
    invariant forall x :: 0 <= x < |g| && dist[x] >= 0 ==> dist[x] <= dist[u] + 1
    invariant forall w :: w in g[u][..i] ==> 0 <= dist[w] <= dist[u] + 1
*/
