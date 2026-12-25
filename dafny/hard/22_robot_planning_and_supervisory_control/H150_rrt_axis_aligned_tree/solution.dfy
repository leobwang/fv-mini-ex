// H150 | RRT whose every edge is collision-free | 45-90 min | datatypes, ghost functions, recursive argmin, for loops, while loop, sequence extensionality, ghost out-parameter, early return, Option, local type inference, given lemma, ghost fold, milestones, RRT, robotics [R69]
// GOAL
//   A rapidly-exploring random tree (RRT) planner, made deterministic so that its output can be
//   specified: the random samples are an input sequence, and every choice is frozen. Points are
//   Pt(x, y) over the integers. An obstacle, and the goal region, is a closed box
//   Box(x0, x1, y0, y1) = [x0, x1] × [y0, y1]; InBox(z, b) says z lies in b. AxisAligned(p, q):
//   p and q share x or y. OnSeg(z, p, q): z is a lattice point of the segment pq, which must be
//   axis-aligned. Hits(p, q, b): some point of pq lies in b (false for every b when pq is not
//   axis-aligned: no z is OnSeg). EdgeFree(p, q, obs): pq is axis-aligned AND hits no box of
//   obs (a seq<Box>); the first conjunct is what rules out a diagonal hop through an obstacle,
//   which no box "hits". PtFree(z, obs): z lies in no box of obs; both end points of an EdgeFree
//   edge are PtFree. Hits is ghost (it quantifies over all points); SweptHits is its
//   loop-free compiled test, and the given lemma SweptHitsIff (proved) says the two agree on
//   axis-aligned segments. Dist is the Manhattan distance |dx| + |dy|. Steer(f, x, step) moves
//   from f toward the sample x by at most step (a nat): along x while f.x != x.x, else along y,
//   so f and Steer(f, x, step) are axis-aligned. A Tree holds nodes and parent indices;
//   TreeOk(t, obs): node 0 is the root and is PtFree, and every node k >= 1 hangs from an earlier
//   node parent[k] < k by an EdgeFree edge. Nearest(nodes, x): the least index of a node at minimal
//   Dist from x. AttachT(t, obs, x, step, n) appends q = Steer(nodes[n], x, step) under parent n if
//   that edge is EdgeFree, else returns t; ExtendT uses n = Nearest(nodes, x); Grow folds ExtendT
//   over the samples. AttachSafe (given; its proof is empty) says AttachT keeps TreeOk for ANY
//   parent choice n. Write Extend (compiled ExtendT), Extract (the parent walk of node k: a path
//   from the root to node k whose points are all PtFree and whose consecutive pairs are all
//   EdgeFree, and the ghost result ids, the indices of its nodes; ParentWalk(t, ids, path) says
//   that path[i] is the point of node ids[i] and that node ids[i - 1] is the parent of node
//   ids[i]), and Plan: from a PtFree start, grow the tree from Tree([start], [0]) one sample at a
//   time, return Some(path) from start into goal as soon as a node lands in goal, and None only if
//   no node of Grow over ALL samples lies in goal (NoNodeIn). A path of one point has no edge, so
//   PtFree is what keeps a blocked start from counting as a safe path. Safety only: no completeness
//   or optimality claim. Nearest, ExtendT, Grow, Hits, PtFree and EdgeFree are ghost, so the code
//   computes them itself.
//
// GUIDE
//   Entries R1–R6, W1–W3: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Extend, Extract and Plan each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Option<T> = None | Some(val: T)

// A lattice point of the plane (integer, fixed-point coordinates).
datatype Pt = Pt(x: int, y: int)

// The closed integer box [x0, x1] × [y0, y1]: an obstacle, or the goal region.
datatype Box = Box(x0: int, x1: int, y0: int, y1: int)

predicate InBox(z: Pt, b: Box) { b.x0 <= z.x <= b.x1 && b.y0 <= z.y <= b.y1 }

function Min(a: int, b: int): int { if a <= b then a else b }
function Max(a: int, b: int): int { if a <= b then b else a }

// p and q lie on one grid line: same x or same y.
predicate AxisAligned(p: Pt, q: Pt) { p.x == q.x || p.y == q.y }

// z is a lattice point of the axis-aligned segment pq (endpoints included).
ghost predicate OnSeg(z: Pt, p: Pt, q: Pt)
{
  AxisAligned(p, q)
  && Min(p.x, q.x) <= z.x <= Max(p.x, q.x) && Min(p.y, q.y) <= z.y <= Max(p.y, q.y)
}

// The segment pq hits the box b.
ghost predicate Hits(p: Pt, q: Pt, b: Box) { exists z :: OnSeg(z, p, q) && InBox(z, b) }

// Loop-free collision test: the extents of pq and b overlap on both axes.
predicate SweptHits(p: Pt, q: Pt, b: Box)
{
  Max(Min(p.x, q.x), b.x0) <= Min(Max(p.x, q.x), b.x1)
  && Max(Min(p.y, q.y), b.y0) <= Min(Max(p.y, q.y), b.y1)
}

// Given (proved): on an axis-aligned segment the loop-free test is exact.
lemma SweptHitsIff(p: Pt, q: Pt, b: Box)
  requires AxisAligned(p, q)
  ensures SweptHits(p, q, b) <==> Hits(p, q, b)
{
  if SweptHits(p, q, b) {
    var z := Pt(Max(Min(p.x, q.x), b.x0), Max(Min(p.y, q.y), b.y0));
    assert OnSeg(z, p, q) && InBox(z, b);
  }
}

// The point z lies in no obstacle.
ghost predicate PtFree(z: Pt, obs: seq<Box>)
{
  forall i :: 0 <= i < |obs| ==> !InBox(z, obs[i])
}

// The edge pq is axis-aligned and misses every obstacle. Its two end points are then free too.
ghost predicate EdgeFree(p: Pt, q: Pt, obs: seq<Box>)
  ensures EdgeFree(p, q, obs) ==> PtFree(p, obs) && PtFree(q, obs)
{
  assert AxisAligned(p, q) ==> OnSeg(p, p, q) && OnSeg(q, p, q);
  AxisAligned(p, q) && forall i :: 0 <= i < |obs| ==> !Hits(p, q, obs[i])
}

function Abs(v: int): int { if v < 0 then -v else v }

// Manhattan distance.
function Dist(p: Pt, q: Pt): int { Abs(p.x - q.x) + Abs(p.y - q.y) }

// v cut to the range [lo, hi].
function Clamp(v: int, lo: int, hi: int): int { Max(lo, Min(v, hi)) }

// One move from f toward the sample x, at most step long: along x first, then along y.
function Steer(f: Pt, x: Pt, step: nat): Pt
{
  if f.x != x.x then Pt(f.x + Clamp(x.x - f.x, -(step as int), step), f.y)
  else Pt(f.x, f.y + Clamp(x.y - f.y, -(step as int), step))
}

// The least index of a node nearest to x (a tie goes to the earlier node).
ghost function Nearest(nodes: seq<Pt>, x: Pt): nat
  requires |nodes| >= 1
  ensures Nearest(nodes, x) < |nodes|
  decreases |nodes|
{
  if |nodes| == 1 then 0
  else
    var j := Nearest(nodes[..|nodes| - 1], x);
    if Dist(nodes[|nodes| - 1], x) < Dist(nodes[j], x) then |nodes| - 1 else j
}

// The tree: node k >= 1 hangs from parent[k]; parent[0] is unused.
datatype Tree = Tree(nodes: seq<Pt>, parent: seq<nat>)

ghost predicate TreeOk(t: Tree, obs: seq<Box>)
{
  |t.nodes| >= 1 && |t.parent| == |t.nodes| && PtFree(t.nodes[0], obs)
  && forall k :: 1 <= k < |t.nodes| ==>
       t.parent[k] < k && EdgeFree(t.nodes[t.parent[k]], t.nodes[k], obs)
}

// Steer from node n toward x; keep the new node only if its edge is free.
ghost function AttachT(t: Tree, obs: seq<Box>, x: Pt, step: nat, n: nat): Tree
  requires n < |t.nodes|
{
  var q := Steer(t.nodes[n], x, step);
  if EdgeFree(t.nodes[n], q, obs) then Tree(t.nodes + [q], t.parent + [n]) else t
}

ghost function ExtendT(t: Tree, obs: seq<Box>, x: Pt, step: nat): Tree
  requires |t.nodes| >= 1
{
  AttachT(t, obs, x, step, Nearest(t.nodes, x))
}

// The tree after the samples xs, one ExtendT per sample.
ghost function Grow(t: Tree, obs: seq<Box>, xs: seq<Pt>, step: nat): Tree
  requires |t.nodes| >= 1
  ensures |Grow(t, obs, xs, step).nodes| >= 1
  decreases |xs|
{
  if |xs| == 0 then t
  else ExtendT(Grow(t, obs, xs[..|xs| - 1], step), obs, xs[|xs| - 1], step)
}

// Given (proved; the verifier needs no step): safety for any choice of parent n.
lemma AttachSafe(t: Tree, obs: seq<Box>, x: Pt, step: nat, n: nat)
  requires TreeOk(t, obs) && n < |t.nodes|
  ensures TreeOk(AttachT(t, obs, x, step, n), obs)
{
}

// path lists the points of the nodes ids, and each node in ids is the parent of the next one.
ghost predicate ParentWalk(t: Tree, ids: seq<nat>, path: seq<Pt>)
{
  |ids| == |path|
  && (forall i :: 0 <= i < |ids| ==> ids[i] < |t.nodes| && path[i] == t.nodes[ids[i]])
  && forall i :: 1 <= i < |ids| ==>
       1 <= ids[i] < |t.parent| && t.parent[ids[i]] == ids[i - 1]
}

// No node of t lies in the goal box.
ghost predicate NoNodeIn(t: Tree, goal: Box)
{
  forall k :: 0 <= k < |t.nodes| ==> !InBox(t.nodes[k], goal)
}
// END SPEC

/* SKELETON · Extend
  Prove the two milestones first (after Plan; each optional: change or delete it). Extend
  itself then needs no proof step.
  1. NearestIdx: one pass that keeps j, the index of the best node so far.
       for i := 1 to |nodes|, invariant j == Nearest(nodes[..i], x)                     R1, W1
     First in the body: the step that lets Nearest(nodes[..i + 1], x) unfold one node.  R1
     Then move j to i only when node i is STRICTLY closer (ties keep the earlier node).
     After the loop: the step that turns nodes[..|nodes|] into nodes.                   R2, W1
  2. EdgeOk: a first-bad scan over obs, with the invariant "no box before i is hit"
     (index form, as in M263). In the body, call SweptHitsIff at obs[i], then
     return false if SweptHits says the edge meets obs[i]; after the loop, return true.  R3, W2
  3. In Extend: n := NearestIdx(t.nodes, x), q := Steer(t.nodes[n], x, step), test the
     edge with EdgeOk, and return the tree with q appended under parent n, or t.
     The verifier knows by itself that t.nodes[n] and q are axis-aligned.
  Checkpoints. A method with no `return` statement reports "on this return path" at the
  opening `{` of its body, and "might be uninitialized" at its closing `}`. The empty body of
  Extend: "a postcondition could not be proved on this return path" at its `{` (related
  location: ensures t' == ExtendT(t, obs, x, step)) and "out-parameter 't'', which is subject
  to definite-assignment rules, might be uninitialized at this return point" at its `}`.
  Calling Nearest in code (var n := Nearest(t.nodes, x);): "ghost variables such as n are
  allowed only in specification contexts", at every use of n and of q. NearestIdx without
  the step in the body: "this invariant could not be proved to be maintained by the loop"; without
  the step after the loop: "a postcondition could not be proved on this return path" at
  NearestIdx's opening `{` (related location: its ensures j == Nearest(nodes, x)); without the
  invariant: that postcondition error plus "index out of range" at nodes[j]. No bound
  invariant on j (such as j < i) is needed: Nearest's ensures gives j < |nodes[..i]|, which is i. EdgeOk without the SweptHitsIff call: the postcondition
  error at `return false`; without the invariant: the same error at `return true` (related
  location, both times: ensures ok <==> EdgeFree(p, q, obs)).
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
method Extend(t: Tree, obs: seq<Box>, x: Pt, step: nat) returns (t': Tree)
  requires |t.nodes| >= 1
  ensures t' == ExtendT(t, obs, x, step)
// END SPEC
{
  var n := NearestIdx(t.nodes, x);
  var q := Steer(t.nodes[n], x, step);
  var ok := EdgeOk(t.nodes[n], q, obs);
  if ok { t' := Tree(t.nodes + [q], t.parent + [n]); } else { t' := t; }
}

/* SKELETON · Extract
  1. Start at node k with the one-point path [t.nodes[k]] and ids := [k]. While cur != 0,
     PREPEND the parent's point to path and the parent's index to ids, and move cur to the
     parent. TreeOk gives parent[cur] < cur, so the walk ends; Dafny guesses `decreases cur`
     by itself. ids is ghost: assign it like any variable, but no compiled line may read it. R5, R6
  2. cur must stay a valid index. Declare it `var cur: nat := k`: then Dafny knows
     0 <= cur <= k by itself (cur is the measure it guessed, and that never exceeds its value
     on entry), so `invariant cur < |t.nodes|` is optional. Written `var cur := k`, a use
     such as cur < |t.nodes| makes Dafny infer cur: int, and 0 <= cur is lost unless another
     invariant gives it back.                                                             R4
  3. One invariant is enough, the last ensures for a walk that has only reached cur:
       ids and path are a parent walk, ids is not empty, starts at cur and ends at k   R5, R6
     After the loop cur == 0, so the walk starts at the root. The other three ensures (the end
     points, PtFree points, EdgeFree pairs) follow from it and TreeOk with no step.
  Checkpoints. Without that invariant: "a postcondition could not be proved on this return path"
  five times at Extract's opening `{`, for the first three ensures. Without `ids := [k]`: "this loop
  invariant could not be proved on entry" and "variable 'ids', which is subject to
  definite-assignment rules, might be uninitialized here" at the invariant, and "out-parameter 'ids'
  ... might be uninitialized at this return point" at Extract's closing `}`. Without the prepend to
  ids: "this invariant could not be proved to be maintained by the loop" (related location: |ids| ==
  |path| in ParentWalk). Without the conjunct that ids ends at k: the postcondition error three
  times, at path[|path| - 1] == t.nodes[k], at the PtFree ensures and at ids[|ids| - 1] == k. With
  `var cur := k` (no `: nat`), the invariant cur < |t.nodes| and then an invariant that reads
  t.nodes[cur], placed before the walk invariant: "index out of range" at t.nodes[cur]. With `: nat`
  and no bound invariant: it verifies.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
method Extract(t: Tree, obs: seq<Box>, k: nat) returns (path: seq<Pt>, ghost ids: seq<nat>)
  requires TreeOk(t, obs) && k < |t.nodes|
  ensures |path| >= 1 && path[0] == t.nodes[0] && path[|path| - 1] == t.nodes[k]
  ensures forall i :: 0 <= i < |path| ==> PtFree(path[i], obs)
  ensures forall i :: 0 <= i < |path| - 1 ==> EdgeFree(path[i], path[i + 1], obs)
  ensures ParentWalk(t, ids, path) && |ids| >= 1 && ids[0] == 0 && ids[|ids| - 1] == k
// END SPEC
{
  var cur: nat := k;
  path := [t.nodes[k]];
  ids := [k];
  while cur != 0
    invariant cur < |t.nodes|
    invariant ParentWalk(t, ids, path) && |ids| >= 1 && ids[0] == cur && ids[|ids| - 1] == k
  {
    var pc := t.parent[cur];
    path := [t.nodes[pc]] + path;
    ids := [pc] + ids;
    cur := pc;
  }
}

/* SKELETON · Plan
  1. t := Tree([start], [0]). If start is already in goal, return Some([start]) at once:
     that makes "no node in goal yet" true before the loop.                              W3
  2. for i := 0 to |samples|, with four invariants:
       the root: |t.nodes| >= 1 and t.nodes[0] == start                                  W3
       the tree is safe: TreeOk(t, obs); it holds at the start because start is PtFree   W3
       t is the fold over the samples so far: t == Grow(Tree([start], [0]), obs, samples[..i], step)   R1, W3
       no node of t is in goal: NoNodeIn(t, goal)                                        W3
  3. In the body: the R1 step for samples first, then t2 := Extend(t, obs, samples[i], step).
     If the LAST node of t2 is in goal, call Extract(t2, obs, |t2.nodes| - 1) and
     return Some of its path. Extract has two results: var path, _ := Extract(...);      R6
     Otherwise t := t2. (When the edge was blocked, t2 == t and its last node is an old one,
     which the invariant already keeps out of goal: no extra test is needed.)            R1, W3
     TreeOk is kept by itself: that is AttachSafe, which the verifier proves with an empty body.
  4. After the loop: the R2 step for samples, then return None.                          R2, W3
  Checkpoints. Without the R1 step: "this invariant could not be proved to be maintained by
  the loop" on the Grow invariant. Without the R2 step, the Grow invariant or the NoNodeIn
  invariant: "a postcondition could not be proved on this return path" at `return None;`
  (related location: the NoNodeIn ensures). Without the early `return Some([start])`:
  "this loop invariant could not be proved on entry" on the NoNodeIn invariant. Without the
  root invariant: the postcondition error at `return Some(path);` (related location: the ensures
  with res.val[0] == start). Without TreeOk: "a precondition for this call could not be
  proved" twice at the Extract call, once per conjunct of TreeOk (related locations:
  TreeOk(t, obs) in Extract's requires, then the line of TreeOk that could not be proved:
  the size line |t.nodes| >= 1 && ... && PtFree(...), and the forall over the edges). With one
  variable for Extract's two results: "the method returns 2 values but is assigned to 1 variable".
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
method Plan(start: Pt, goal: Box, obs: seq<Box>, samples: seq<Pt>, step: nat)
  returns (res: Option<seq<Pt>>)
  requires PtFree(start, obs)
  ensures res.Some? ==>
            |res.val| >= 1 && res.val[0] == start && InBox(res.val[|res.val| - 1], goal)
  ensures res.Some? ==> forall i :: 0 <= i < |res.val| ==> PtFree(res.val[i], obs)
  ensures res.Some? ==>
            forall i :: 0 <= i < |res.val| - 1 ==> EdgeFree(res.val[i], res.val[i + 1], obs)
  ensures res.None? ==> NoNodeIn(Grow(Tree([start], [0]), obs, samples, step), goal)
// END SPEC
{
  var t := Tree([start], [0]);
  if InBox(start, goal) { return Some([start]); }
  for i := 0 to |samples|
    invariant |t.nodes| >= 1 && t.nodes[0] == start
    invariant TreeOk(t, obs)
    invariant t == Grow(Tree([start], [0]), obs, samples[..i], step)
    invariant NoNodeIn(t, goal)
  {
    assert samples[..i + 1][..i] == samples[..i];
    var t2 := Extend(t, obs, samples[i], step);
    if InBox(t2.nodes[|t2.nodes| - 1], goal) {
      var path, _ := Extract(t2, obs, |t2.nodes| - 1);
      return Some(path);
    }
    t := t2;
  }
  assert samples[..|samples|] == samples;
  return None;
}

// MILESTONE (optional: change or delete)
// The compiled Nearest: one pass, keeping the best index so far.
method NearestIdx(nodes: seq<Pt>, x: Pt) returns (j: nat)
  requires |nodes| >= 1
  ensures j == Nearest(nodes, x)
{
  j := 0;
  for i := 1 to |nodes|
    invariant j == Nearest(nodes[..i], x)
  {
    assert nodes[..i + 1][..i] == nodes[..i];
    if Dist(nodes[i], x) < Dist(nodes[j], x) { j := i; }
  }
  assert nodes[..|nodes|] == nodes;
}

// MILESTONE (optional: change or delete)
// The compiled EdgeFree for an axis-aligned edge: one SweptHits test per obstacle.
method EdgeOk(p: Pt, q: Pt, obs: seq<Box>) returns (ok: bool)
  requires AxisAligned(p, q)
  ensures ok <==> EdgeFree(p, q, obs)
{
  for i := 0 to |obs|
    invariant forall j :: 0 <= j < i ==> !Hits(p, q, obs[j])
  {
    SweptHitsIff(p, q, obs[i]);
    if SweptHits(p, q, obs[i]) { return false; }
  }
  return true;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three loops do all the work: an argmin scan for Nearest (W1), a first-hit scan over the
    obstacles (W2), and the driver over the samples (W3); Extract walks parent pointers back
    to the root, prepending (R5), and records the node indices in ids (R6). Every loop whose
    invariant mentions a ghost fold over a prefix needs the two extensionality steps of R1 and R2.
H2. NearestIdx: invariant j == Nearest(nodes[..i], x). EdgeOk: SweptHitsIff at obs[i] before
    the test (R3). Extract: cur: nat (R4) and the last ensures with cur for 0. Plan: the root,
    TreeOk, the Grow invariant, NoNodeIn; test only the LAST node of the extended tree.
H3. Steps: assert nodes[..i + 1][..i] == nodes[..i];  and after the loop
    assert nodes[..|nodes|] == nodes;  (the same two for samples in Plan).
    Extract: var cur: nat := k;
      invariant ParentWalk(t, ids, path) && |ids| >= 1 && ids[0] == cur && ids[|ids| - 1] == k
    Plan: invariant t == Grow(Tree([start], [0]), obs, samples[..i], step)
          invariant NoNodeIn(t, goal)
*/
