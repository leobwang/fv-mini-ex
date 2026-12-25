// H046 | Topological sort with a cycle certificate | 60-90 min | adjacency matrix, Kahn's algorithm, sets, early return, lemma out-parameters, named existentials, matching loops, pigeonhole, ghost certificates
// GOAL
//   M is a directed graph on the vertices 0 .. n - 1, n = |M|, given as an adjacency matrix:
//   M[u][v] is true when there is an edge u -> v. SquareB(M): every row has n entries. Self-loops
//   (M[u][u]) are allowed. Distinct(p): no entry of p occurs twice. A cycle, CycleIn(M, p), is a
//   sequence p of >= 2 vertices, each with an edge to the next, that ends where it starts.
//   TopoSort returns either ok and a topological order of M (every vertex once: |order| == n,
//   entries < n, Distinct; and every edge goes strictly forward: for positions i <= j there is no
//   edge order[j] -> order[i], so i == j rules out self-loops), or not ok, and then a cycle
//   exists. That certificate is a proof of exists p :: CycleIn(M, p), carried by ghost code:
//   nothing is returned for it at run time. Kahn's idea: repeatedly place a vertex with no edge
//   into it from the vertices not yet placed; when there is none, walk backwards through such
//   edges until a vertex repeats.
//
// GUIDE
//   Entries R1–R7 and W1–W3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used. The four
//   milestones after it are its helpers.

/* SKELETON · TopoSort
  1. S, the set of vertices not placed yet, starts as all of 0 .. n - 1. Build it with a loop
     that adds x, keeping its members below x and its size |S| == x: the size is what step 5
     needs, and a set comprehension gives neither the size nor a trigger.                    R1
  2. order := []; one main loop, for k := 0 to n. Each round asks FindSource (milestone 1) for
     a vertex v in S with no edge from a vertex of S into v. Found: order := order + [v];
     S := S - {v};                                                                        R2, W1
  3. Invariants of the main loop, by role and shape:
       sizes: |order| == k and |S| == n - k;
       S lies inside 0 .. n - 1: forall y :: y in S ==> …;
       every placed vertex is below n and no longer in S: forall i :: 0 <= i < k ==> …;
       Distinct(order);
       edges inside order go forward: the second ok ==> ensures, with k for |order|;
       no vertex of S has an edge into a placed vertex: forall y, i :: y in S && 0 <= i < k ==> ….
     The last one is what lets v go last: v is still in S, so it has no edge back into order.
     The "for all y in S" invariants survive S := S - {v} with no step (R2's second probe).   R2
  4. FindSource (milestone 1). Outer loop over the candidates x; for x in S an inner flag
     search over u for an edge u -> x from S (R3); at the first x with none, return true, x.
     The outer invariant "every y in S below x has a predecessor in S" uses HasPred.  R3, R4, W2
  5. Not found: every vertex of S has a predecessor in S. k < n, so |S| > 0 and a member x can
     be picked: ghost var x :| x in S; BackwardWalk (milestone 2) from x with n gives a walk of
     n + 1 vertices, kept as ghost var p := BackwardWalk(…); (R5's R5_call); RepeatGivesCycle
     (milestone 4) turns it into the certificate. Then return false; order may be anything,
     since the spec says nothing about it when !ok.                                     R2, R5, W1
  6. BackwardWalk: recursion on k. Pick a predecessor u of x in S from HasPred, call
     BackwardWalk on (u, k - 1), append x. The pick gets only the facts you write in it (R4's
     fourth probe). HasPred is a named predicate on purpose: written as an inline `exists`, its
     requires is a matching loop (R4).                                                    R4, R5
  7. DistinctBelow (milestone 3): M072's counting, with your own Elems, its member lemma, the
     size lemma for no repeats and the range lemma (R7). RepeatGivesCycle (milestone 4): split
     on Distinct(p); in that branch DistinctBelow gives |p| <= n < |p|; after the split pick
     i < j with p[i] == p[j] and write the cycle between them down as the witness.        R6, R7, W3
  8. After the main loop, ok := true: the invariants at k = n are the postconditions.
  Checkpoints, with the milestones proved. The main-loop results below are the same whether the
  invariants bound positions by k or by |order|, and whether the last one is one `forall y, i`
  or a `forall y` around a `forall i` (both measured). Without |S| == n - k: one error,
  "cannot establish the existence of LHS values that satisfy the such-that predicate", at
  ghost var x :| x in S. S built as `set y | 0 <= y < n`, or by the loop without its |S| == x:
  "this loop invariant could not be proved on entry" on the size invariant |S| == n - k
  (the set comprehension also gets the warning "Could not find a trigger for this quantifier",
  an error under ./check). Without "no vertex of S has an edge into a placed vertex": "this
  invariant could not be proved to be maintained by the loop" on the forward-edges invariant.
  Keeping only order[i] < n of the placed-vertex invariant: the same error on Distinct(order).
  Without the RepeatGivesCycle call: "a postcondition could not be proved on this return path"
  at return false. In FindSource, without the inner pred ==> HasPred(…) invariant: "not
  maintained" on the outer invariant; without the !pred one: "a postcondition could not be
  proved" at return true, x. In BackwardWalk, the call on k instead of k - 1: "decreases clause
  might not decrease". In RepeatGivesCycle, without the DistinctBelow call: "cannot establish the
  existence of LHS values …" at var i, j :| …; without the final assert: "a postcondition could
  not be proved" on exists c :: CycleIn(M, c). In DistinctBelow, without the member lemma's
  call: "a precondition for this call could not be proved" at the range lemma's call. HasPred
  written out as its `exists` everywhere it is used: "Verification out of resource" on TopoSort
  and on BackwardWalk.
*/

// BEGIN SPEC
ghost predicate SquareB(M: seq<seq<bool>>) {
  forall u :: 0 <= u < |M| ==> |M[u]| == |M|
}

ghost predicate Distinct(p: seq<nat>) {
  forall i, j :: 0 <= i < j < |p| ==> p[i] != p[j]
}

ghost predicate CycleIn(M: seq<seq<bool>>, p: seq<nat>)
  requires SquareB(M)
{
  |p| >= 2 && (forall i :: 0 <= i < |p| ==> p[i] < |M|) &&
  (forall i :: 0 <= i < |p| - 1 ==> M[p[i]][p[i + 1]]) && p[0] == p[|p| - 1]
}

method TopoSort(M: seq<seq<bool>>) returns (ok: bool, order: seq<nat>)
  requires SquareB(M)
  ensures ok ==> |order| == |M| && (forall k :: 0 <= k < |order| ==> order[k] < |M|) && Distinct(order)
  ensures ok ==> forall i, j :: 0 <= i <= j < |order| ==> !M[order[j]][order[i]]
  ensures !ok ==> exists p :: CycleIn(M, p)
// END SPEC
{
  var n := |M|;
  var S: set<nat> := {};
  for x := 0 to n
    invariant forall y :: y in S ==> y < x
    invariant |S| == x  // WHY: `set y | 0 <= y < n` has no trigger and no known size
  {
    S := S + {x};
  }
  order := [];
  for k := 0 to n
    invariant |order| == k && |S| == n - k
    invariant forall y :: y in S ==> y < n
    invariant forall i :: 0 <= i < k ==> order[i] < n && order[i] !in S
    invariant Distinct(order)
    invariant forall i, j :: 0 <= i <= j < k ==> !M[order[j]][order[i]]
    invariant forall y, i :: y in S && 0 <= i < k ==> !M[y][order[i]]  // WHY: lets the next v go last
  {
    var found, v := FindSource(M, S);
    if !found {
      ghost var x :| x in S;  // WHY: |S| == n - k > 0
      ghost var p := BackwardWalk(M, S, x, n);
      RepeatGivesCycle(M, p);
      return false, order;
    }
    order := order + [v];
    S := S - {v};
  }
  ok := true;
}

// MILESTONE (optional: change or delete; FindSource and BackwardWalk use HasPred)
// HasPred(M, S, x): some vertex of S has an edge into x. Keep it a named predicate: the same
// `exists` written inline in a `forall` is a matching loop (guide.dfy, R4).
// FindSource: a vertex of S with no edge into it from S, or the fact that there is none.
ghost predicate HasPred(M: seq<seq<bool>>, S: set<nat>, x: nat) {
  exists u :: u in S && u < |M| && x < |M[u]| && M[u][x]
}

method FindSource(M: seq<seq<bool>>, S: set<nat>) returns (found: bool, v: nat)
  requires SquareB(M)
  ensures found ==> v in S && v < |M| && forall u :: u in S && u < |M| ==> !M[u][v]
  ensures !found ==> forall x :: x in S && x < |M| ==> HasPred(M, S, x)
{
  for x := 0 to |M|
    invariant forall y :: y in S && y < x ==> HasPred(M, S, y)
  {
    if x in S {
      var pred := false;
      for u := 0 to |M|
        invariant pred ==> HasPred(M, S, x)
        invariant !pred ==> forall w :: w in S && w < u ==> !M[w][x]
      {
        if u in S && M[u][x] { pred := true; }
      }
      if !pred { return true, x; }
    }
  }
  return false, 0;
}

// MILESTONE (optional: change or delete)
// If every vertex of S has a predecessor in S, walk backwards from x: a walk of k + 1 vertices
// ending at x.
lemma {:induction false} BackwardWalk(M: seq<seq<bool>>, S: set<nat>, x: nat, k: nat) returns (p: seq<nat>)
  requires SquareB(M) && x in S
  requires forall y :: y in S ==> y < |M| && HasPred(M, S, y)
  ensures |p| == k + 1 && p[k] == x
  ensures forall i :: 0 <= i < |p| ==> p[i] < |M|
  ensures forall i :: 0 <= i < |p| - 1 ==> M[p[i]][p[i + 1]]
  decreases k
{
  if k == 0 {
    p := [x];
  } else {
    var u :| u in S && u < |M| && x < |M[u]| && M[u][x];  // WHY: HasPred(M, S, x) opens here, for this x only
    p := BackwardWalk(M, S, u, k - 1);
    p := p + [x];
  }
}

// MILESTONE (optional: change or delete)
// Pigeonhole: a sequence with no repeated entry, all entries below n, has at most n entries.
lemma DistinctBelow(p: seq<nat>, n: nat)
  requires Distinct(p) && forall i :: 0 <= i < |p| ==> p[i] < n
  ensures |p| <= n
{
  ElemsIn(p);
  DistinctCard(p);
  CardBelow(Elems(p), n);
}

ghost function Elems(p: seq<nat>): set<nat> {
  if |p| == 0 then {} else Elems(p[..|p| - 1]) + {p[|p| - 1]}
}

lemma ElemsIn(p: seq<nat>)
  ensures forall x :: x in Elems(p) ==> x in p
{
  // WHY: empty: Dafny's automatic induction proves it
}

lemma DistinctCard(p: seq<nat>)
  requires Distinct(p)
  ensures |Elems(p)| == |p|
{
  if |p| > 0 {
    DistinctCard(p[..|p| - 1]);
    ElemsIn(p[..|p| - 1]);  // WHY: the last entry is not in Elems of the prefix
  }
}

lemma CardBelow(S: set<nat>, n: nat)
  requires forall x :: x in S ==> x < n
  ensures |S| <= n
{
  if n > 0 {
    CardBelow(S - {n - 1}, n - 1);
  }
}

// MILESTONE (optional: change or delete)
// A walk with more than n vertices repeats one, and the part between the two visits is a cycle.
lemma RepeatGivesCycle(M: seq<seq<bool>>, p: seq<nat>)
  requires SquareB(M) && |p| > |M|
  requires forall i :: 0 <= i < |p| ==> p[i] < |M|
  requires forall i :: 0 <= i < |p| - 1 ==> M[p[i]][p[i + 1]]
  ensures exists c :: CycleIn(M, c)
{
  if Distinct(p) {
    DistinctBelow(p, |M|);  // WHY: |p| <= |M| < |p|: this branch is impossible
  }
  var i, j :| 0 <= i < j < |p| && p[i] == p[j];
  assert CycleIn(M, p[i..j + 1]);  // WHY: an `exists` goal needs its witness written down
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two outcomes, two jobs. Placing vertices: a set S of unplaced vertices (R1, R2) and a search
    for one with no edge into it from S (R3, W2). Failing: every vertex of S has a predecessor in
    S, so walking backwards never stops (R5); a walk longer than n repeats a vertex (R7, W3), and
    the repeat is the cycle (R6).
H2. Main loop invariants: the sizes |order| == k and |S| == n - k (W1), S below n, placed
    vertices out of S, Distinct(order), edges in order go forward, and no edge from S into
    order. FindSource: W2 with M[u][x] for (u, x) in E. BackwardWalk: R5's recursion with a
    predecessor picked by `var u :| …` (R4). DistinctBelow and RepeatGivesCycle: W3.
H3. invariant |order| == k && |S| == n - k
    invariant forall y :: y in S ==> y < n
    invariant forall i :: 0 <= i < k ==> order[i] < n && order[i] !in S
    invariant Distinct(order)
    invariant forall i, j :: 0 <= i <= j < k ==> !M[order[j]][order[i]]
    invariant forall y, i :: y in S && 0 <= i < k ==> !M[y][order[i]]
    not found:  ghost var x :| x in S; ghost var p := BackwardWalk(M, S, x, n);
                RepeatGivesCycle(M, p); return false, order;
    BackwardWalk:  var u :| u in S && u < |M| && x < |M[u]| && M[u][x];
                   p := BackwardWalk(M, S, u, k - 1); p := p + [x];
    RepeatGivesCycle:  if Distinct(p) { DistinctBelow(p, |M|); }
                       var i, j :| 0 <= i < j < |p| && p[i] == p[j]; assert CycleIn(M, p[i..j + 1]);
*/
