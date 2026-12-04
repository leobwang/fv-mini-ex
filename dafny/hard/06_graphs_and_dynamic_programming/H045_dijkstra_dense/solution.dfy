// H045 | Dijkstra on a dense graph | 90-120 min | Dijkstra, greedy invariant, minimum scan, break, ghost set, ghost witnesses, {:trigger}, lemma out-parameter, first exit, nested loops, {:isolate_assertions} [R27]
// GOAL
//   W is a complete digraph with weights: the vertices are 0..n-1, n = |W|, and W[u][v] >= 0 is the
//   weight of the edge u -> v; Square(W) says W is an n-by-n matrix. A path p is a nonempty
//   sequence of vertices (any sequence: every edge exists), and Path(W, p, s, t) says it runs from
//   s to t. Weight(W, p) sums its |p| - 1 edge weights from the FRONT. There are no missing edges,
//   so every v is reachable and d needs no infinity (the [R27] statement in the other tracks
//   allows missing edges and gives unreachable vertices infinity). Return a fresh array d with
//   d[v] the least weight of a path from s to v: SomePath(W, s, v, d[v]), some path from s to v
//   weighs exactly d[v] (a witness), and NoShorter(W, s, v, d[v]), no path from s to v weighs
//   less (a bound); d[s] == 0. Use dense Dijkstra: settle s, then each round settle the
//   unsettled vertex with the least d (one scan of the n entries) and relax the edges out of it.
//   Dijkstra carries {:isolate_assertions}: Dafny proves each assertion and invariant in its own
//   run, so the cost of one does not depend on how the others are worded (the reference solution
//   also verifies without it, but some rewordings of its invariants then exceed the limit).
//
// GUIDE
//   Entries R1–R5 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Dijkstra
  "Settled" vertices have their final d; the rest have the best d found so far. done[v] (code)
  says v is settled, and the ghost set S holds the same vertices, so that it can be counted.
  1. Settle s at once: d[v] is 0 for s and W[s][v] for every other v (an initializer lambda);
     done is true only at s; S == {s}. A ghost seq P of witness paths: P[s] == [s] and
     P[v] == [s, v] for the others. Make done a seq<bool> (done := done[m := true] in step 5),
     not an array: step 6 then cannot change it. The witness invariant of step 3 holds on
     entry with no extra line: Dafny unfolds Weight(W, [s, v]) to W[s][v] by itself.        R3
  2. The main loop is `while true`, left by a break when no vertex is unsettled. Each round
     adds one vertex to S, so write `decreases |W| - |S|`. It stays >= 0 because of the
     CardBelow call in step 5; no invariant |S| <= |W| is needed.                            R2
  3. Main invariants, by role. Each line is one invariant (bounds: one per fact), a `forall`
     over x (or u) guarded by `0 <= x < |W|` or `u in S`; the cheatsheet section "The
     invariants no entry covers" explains settled, relaxed and witnesses.
       bounds:     |done| and |P| are |W|; S's members are < |W|, s is one of them; v is in S
                   exactly when done[v]; d[s] == 0
       witnesses:  every P[x] is a path from s to x (Path), and Weight(W, P[x]) == d[x]. Give
                   the second one the trigger {:trigger P[x]}: Dafny would also fire it at
                   every read of d                                                            R3
       settled:    every u in S has NoShorter(W, s, u, d[u])
       relaxed:    every u in S and x < |W| not in S have d[x] <= d[u] + W[u][x]
  4. Scan for the unsettled vertex m with the least d: m starts at |W| (none yet), and the for
     loop keeps three facts. If m is still |W| after the scan, break: every vertex is done.  R1
  5. Settle m. Call SettledBound with d[..] (it gives NoShorter for m), then CardBelow on
     S + {m} (so |S| + 1 <= |W|), then mark m done and add it to S.                     R2, W2
  6. Relax: a for loop over every v. If v is unsettled and d[m] + W[m][v] < d[v], call
     WeightSnoc on P[m] and v (E094), then d[v] gets d[m] + W[m][v] and P[v] gets P[m] + [v].
     The loop writes d and P, so it restates every main invariant that mentions d or P (M068),
     with "relaxed" weakened to what holds part way: for u == m, only the x already scanned
     (x < v). The facts about done and S need no restating: the loop assigns neither.
  7. After the loop: the break says every vertex is done, so "settled" is the NoShorter half.
     The SomePath half needs the witness fact at d[v], which its trigger P[x] does not see:
     a forall statement over v that asserts the witness for P[v].                             R3
  The milestones: SettledBound (step 5) and its helpers FirstExit (R4) and WeightSplit (R5);
  CardBelow (step 5); WeightSnoc (step 6). In guide.dfy, W1 is steps 2, 4 and 5 on numbers
  (take the least unused value, round after round), and W2 is SettledBound's proof on
  positions of a number line.
  Checkpoints, measured on the solution, each by deleting one step. Without the trigger on
  both witness invariants: "Verification out of resource" on the relax loop's witness
  invariant; if the bounds are written with a local n := |W| (x < n, m == n), a second one on
  the scan's minimum invariant (m < n ==> …); with |W| written out, only the first. Without
  the final forall statement: "a postcondition could not be proved on this return path", on
  the SomePath ensures. Without the CardBelow call: "decreases expression must be bounded
  below by 0 at end of loop iteration", on the decreases clause. Without the SettledBound
  call: "this loop invariant could not be proved on entry", on the relax loop's "settled"
  invariant. Without the WeightSnoc call: "this invariant could not be proved to be
  maintained by the loop", on the relax loop's witness invariant. With "relaxed" in the relax
  loop written exactly as in the main loop (no x < v): "this loop invariant could not be
  proved on entry", on it. These last five do not depend on n versus |W|.
*/

// BEGIN SPEC
ghost predicate Square(W: seq<seq<nat>>) {
  forall i :: 0 <= i < |W| ==> |W[i]| == |W|
}

ghost function Weight(W: seq<seq<nat>>, p: seq<nat>): nat
  requires Square(W)
  requires forall i :: 0 <= i < |p| ==> p[i] < |W|
{
  if |p| <= 1 then 0 else W[p[0]][p[1]] + Weight(W, p[1..])
}

ghost predicate Path(W: seq<seq<nat>>, p: seq<nat>, s: nat, t: nat) {
  |p| >= 1 && (forall i :: 0 <= i < |p| ==> p[i] < |W|) && p[0] == s && p[|p| - 1] == t
}

ghost predicate SomePath(W: seq<seq<nat>>, s: nat, t: nat, x: nat)
  requires Square(W)
{
  exists p :: Path(W, p, s, t) && Weight(W, p) == x
}

ghost predicate NoShorter(W: seq<seq<nat>>, s: nat, t: nat, x: nat)
  requires Square(W)
{
  forall p :: Path(W, p, s, t) ==> x <= Weight(W, p)
}

method {:isolate_assertions} Dijkstra(W: seq<seq<nat>>, s: nat) returns (d: array<nat>)
  requires Square(W) && s < |W|
  ensures fresh(d) && d.Length == |W|
  ensures d[s] == 0
  ensures forall v :: 0 <= v < |W| ==> SomePath(W, s, v, d[v]) && NoShorter(W, s, v, d[v])
// END SPEC
{
  var n := |W|;
  d := new nat[n](v requires 0 <= v < n => if v == s then 0 else W[s][v]);
  var done := seq(n, v => v == s);
  ghost var S: set<nat> := {s};
  ghost var P: seq<seq<nat>> := seq(n, v => if v == s then [s] else [s, v]);
  while true
    invariant |done| == n && |P| == n
    invariant forall x :: x in S ==> x < n
    invariant s in S
    invariant forall x :: 0 <= x < n ==> (x in S <==> done[x])
    invariant d[s] == 0
    invariant forall x :: 0 <= x < n ==> Path(W, P[x], s, x)
    // WHY: with the trigger d[x] (Dafny's other pick), every read of d fires this fact.
    invariant forall x {:trigger P[x]} :: 0 <= x < n ==> Weight(W, P[x]) == d[x]
    invariant forall u :: u in S ==> NoShorter(W, s, u, d[u])
    invariant forall u, x :: u in S && 0 <= x < n && x !in S ==> d[x] <= d[u] + W[u][x]
    decreases n - |S|
  {
    var m := n;
    for v := 0 to n
      invariant m <= n
      invariant m == n ==> forall x :: 0 <= x < v ==> done[x]
      invariant m < n ==> !done[m] && forall x :: 0 <= x < v && !done[x] ==> d[m] <= d[x]
    {
      if !done[v] && (m == n || d[v] < d[m]) { m := v; }
    }
    if m == n { break; }
    SettledBound(W, d[..], S, s, m);
    // WHY: |S + {m}| == |S| + 1 <= n, so the measure n - |S| was > 0.
    CardBelow(S + {m}, n);
    done := done[m := true];
    S := S + {m};
    for v := 0 to n
      invariant |P| == n && d[s] == 0
      invariant forall x :: 0 <= x < n ==> Path(W, P[x], s, x)
      invariant forall x {:trigger P[x]} :: 0 <= x < n ==> Weight(W, P[x]) == d[x]
      invariant forall u :: u in S ==> NoShorter(W, s, u, d[u])
      // WHY: m's edges are relaxed only up to v so far.
      invariant forall u, x :: u in S && 0 <= x < n && x !in S && (u != m || x < v) ==> d[x] <= d[u] + W[u][x]
    {
      if !done[v] && d[m] + W[m][v] < d[v] {
        WeightSnoc(W, P[m], v);
        d[v] := d[m] + W[m][v];
        P := P[v := P[m] + [v]];
      }
    }
  }
  // WHY: SomePath(W, s, v, d[v]) mentions no P[v], so the witness fact needs this mention.
  forall v | 0 <= v < n ensures SomePath(W, s, v, d[v]) {
    assert Path(W, P[v], s, v) && Weight(W, P[v]) == d[v];
  }
}

// MILESTONE (optional: change or delete)
// The greedy step. If every settled u is final (NoShorter), every unsettled x has
// d[x] <= d[u] + W[u][x] for every settled u, and m is an unsettled vertex with the least d,
// then m is final too. A path from s to m leaves S somewhere (FirstExit): split it there
// (WeightSplit); the part inside S weighs at least d of its end, and the first edge out adds
// at least enough to reach d[m].
lemma SettledBound(W: seq<seq<nat>>, d: seq<nat>, S: set<nat>, s: nat, m: nat)
  requires Square(W) && |d| == |W| && s in S
  requires forall u :: u in S ==> u < |W| && NoShorter(W, s, u, d[u])
  requires forall u, x :: u in S && 0 <= x < |W| && x !in S ==> d[x] <= d[u] + W[u][x]
  requires m < |W| && m !in S
  requires forall x :: 0 <= x < |W| && x !in S ==> d[m] <= d[x]
  ensures NoShorter(W, s, m, d[m])
{
  forall p | Path(W, p, s, m) ensures d[m] <= Weight(W, p) {
    var k := FirstExit(S, p);
    WeightSplit(W, p, k);
  }
}

// MILESTONE (optional: change or delete)
// A sequence that starts in S and ends outside S has a step from inside to outside. (The
// recursion on p[1..] returns the first such step; the ensures, and SettledBound, need only one.)
lemma {:induction false} FirstExit(S: set<nat>, p: seq<nat>) returns (k: nat)
  requires |p| >= 1 && p[0] in S && p[|p| - 1] !in S
  ensures k + 1 < |p| && p[k] in S && p[k + 1] !in S
  decreases |p|
{
  if p[1] !in S {
    k := 0;
  } else {
    k := FirstExit(S, p[1..]);
    // WHY: an index into p[1..] is one less than the same position in p.
    k := k + 1;
  }
}

// MILESTONE (optional: change or delete)
// Cutting a path at position k: the part up to p[k] and the part from p[k] (both keep p[k]).
lemma {:induction false} WeightSplit(W: seq<seq<nat>>, p: seq<nat>, k: nat)
  requires Square(W) && k < |p|
  requires forall i :: 0 <= i < |p| ==> p[i] < |W|
  ensures Weight(W, p) == Weight(W, p[..k + 1]) + Weight(W, p[k..])
  decreases k
{
  if k > 0 {
    assert p[..k + 1][1..] == p[1..][..k];
    WeightSplit(W, p[1..], k - 1);
  }
}

// MILESTONE (optional: change or delete)
// A set of naturals that are all below n has at most n members (M072's CardBelow, reused).
lemma {:induction false} CardBelow(S: set<nat>, n: nat)
  requires forall x :: x in S ==> x < n
  ensures |S| <= n
  decreases n
{
  if n > 0 { CardBelow(S - {n - 1}, n - 1); }
}

// MILESTONE (optional: change or delete)
// E094's lemma, reused: appending v to a path adds the weight of its last edge.
lemma {:induction false} WeightSnoc(W: seq<seq<nat>>, p: seq<nat>, v: nat)
  requires Square(W)
  requires |p| >= 1 && v < |W|
  requires forall i :: 0 <= i < |p| ==> p[i] < |W|
  ensures Weight(W, p + [v]) == Weight(W, p) + W[p[|p| - 1]][v]
  decreases |p|
{
  if |p| >= 2 {
    assert (p + [v])[1..] == p[1..] + [v];
    WeightSnoc(W, p[1..], v);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Settle s first, so every vertex starts with a real d and a witness path [s, v] (no
    infinity). Each round: scan for the least unsettled d (R1), break if none, settle it, relax
    its edges. Count the settled vertices with a ghost set for the measure (R2); keep a ghost
    witness path per vertex, triggered on P[x] (R3).
H2. Why the minimum m is final (SettledBound): every path from s to m leaves the settled set at
    some step p[k] -> p[k + 1] (FirstExit, R4). Up to p[k] it weighs at least d[p[k]] (settled),
    and d[p[k]] + W[p[k]][p[k + 1]] >= d[p[k + 1]] >= d[m] ("relaxed", then m is the least).
    WeightSplit (R5) cuts the path at k. W2 is this proof on a number line.
H3. invariant |done| == n && |P| == n            invariant forall x :: x in S ==> x < n
    invariant s in S                             invariant forall x :: 0 <= x < n ==> (x in S <==> done[x])
    invariant d[s] == 0                          invariant forall x :: 0 <= x < n ==> Path(W, P[x], s, x)
    invariant forall x {:trigger P[x]} :: 0 <= x < n ==> Weight(W, P[x]) == d[x]
    invariant forall u :: u in S ==> NoShorter(W, s, u, d[u])
    invariant forall u, x :: u in S && 0 <= x < n && x !in S ==> d[x] <= d[u] + W[u][x]
    decreases n - |S|        (n is |W|)
    Scan:  invariant m <= n   invariant m == n ==> forall x :: 0 <= x < v ==> done[x]
           invariant m < n ==> !done[m] && forall x :: 0 <= x < v && !done[x] ==> d[m] <= d[x]
    Relax: the main-loop invariants that mention d or P, the last one guarded by (u != m || x < v).
*/
