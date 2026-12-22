// H149 | RRT tree: every returned path is collision-free | 45-90 min | learner-written data-structure invariant, parent-index walk, reversing a Vec, by (nonlinear_arith), assert forall, exec check of a forall [R69]
// GOAL
//   A rapidly-exploring random tree (RRT, a sampling planner of OMPL, used by MoveIt) grows a
//   tree of robot positions from the start position, and reads a path off it. Prove that whatever
//   it returns is safe. How good the samples are is not the topic: the caller picks any sample and
//   any node as "nearest", so the contracts cover every sampler and every nearest-neighbour search.
//   There is no claim that a path is found, or that it is short.
//   Units are mm. A point Pt has i32 coordinates within +-(2^30 - 1) (in_range). An obstacle is a
//   closed axis-parallel box Aabb (a box with min > max contains nothing). A Tree holds nodes
//   (nodes[0] is the root), parent (the index of each node's parent; the root has none, so
//   parent[0] is never read) and obs, the fixed obstacles.
//   An edge from a to b passes the planner's check, edge_ok(a, b, obs), when b is at most STEP away
//   from a on each axis and the bounding box of a and b (bbox, the smallest box holding both)
//   overlaps no obstacle. The check is conservative: it may refuse a segment that is free.
//   Geometry without fractions: with integers den > 0 and 0 <= t <= den, the point t/den of the way
//   from a to b is (px / den, py / den), where px = (den - t) * a.x + t * b.x (py alike); that is
//   on_segment. covers(o, den, px, py) says box o contains (px / den, py / den). node_free(p, obs):
//   no obstacle contains p. collision_free(a, b, obs): no obstacle contains any point of the
//   segment. Example: a = (0, 0), b = (400, 100), den = 4, t = 1 gives px = 400, py = 100, the
//   point (100, 25).
//   Prove that the check is sound (edge_ok_is_collision_free), and implement
//     new      a tree with only the root,
//     extend   add q as a child of node near, exactly when near is a node and the edge passes,
//     path_to  a path from the root to node i: every point free, every step a checked edge and
//              collision-free. The contract promises safety only; it does not say that the points
//              are nodes of the tree. Following the parent links is how you find such a path.
//   You also write the invariant wf that connects them: which facts about the tree make path_to
//   possible? Real trees are deep and a robot's stack is small, so walk with loops, not recursion.
//   The range of the coordinates makes every difference fit in i32, and the exec code needs no
//   product (they occur only in the proof, on int), so i128 is banned.
// BANNED: i128
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used. The three
//   MILESTONE helpers are optional.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// the longest step of the planner, per axis, in mm
const STEP: i32 = 500;

#[derive(Clone, Copy)]
struct Pt {
    x: i32,
    y: i32,
}

#[derive(Clone, Copy)]
struct Aabb {
    min_x: i32,
    min_y: i32,
    max_x: i32,
    max_y: i32,
}

struct Tree {
    nodes: Vec<Pt>,
    parent: Vec<usize>,
    obs: Vec<Aabb>,
}

// |p.x| and |p.y| are at most 2^30 - 1
spec fn in_range(p: Pt) -> bool {
    -0x3FFF_FFFF <= p.x <= 0x3FFF_FFFF && -0x3FFF_FFFF <= p.y <= 0x3FFF_FFFF
}

// the smallest box that holds a and b
spec fn bbox(a: Pt, b: Pt) -> Aabb {
    Aabb {
        min_x: if a.x <= b.x { a.x } else { b.x },
        min_y: if a.y <= b.y { a.y } else { b.y },
        max_x: if a.x <= b.x { b.x } else { a.x },
        max_y: if a.y <= b.y { b.y } else { a.y },
    }
}

spec fn overlaps(a: Aabb, b: Aabb) -> bool {
    a.min_x <= b.max_x && b.min_x <= a.max_x && a.min_y <= b.max_y && b.min_y <= a.max_y
}

// the planner's edge check
spec fn edge_ok(a: Pt, b: Pt, obs: Seq<Aabb>) -> bool {
    &&& -STEP <= b.x - a.x <= STEP
    &&& -STEP <= b.y - a.y <= STEP
    &&& forall|j: int| 0 <= j < obs.len() ==> !overlaps(bbox(a, b), #[trigger] obs[j])
}

// the point (px / den, py / den) lies t / den of the way from a to b
spec fn on_segment(a: Pt, b: Pt, den: int, t: int, px: int, py: int) -> bool {
    &&& den > 0
    &&& 0 <= t <= den
    &&& px == (den - t) * a.x + t * b.x
    &&& py == (den - t) * a.y + t * b.y
}

// the box o contains the point (px / den, py / den)
spec fn covers(o: Aabb, den: int, px: int, py: int) -> bool {
    den * o.min_x <= px <= den * o.max_x && den * o.min_y <= py <= den * o.max_y
}

spec fn node_free(p: Pt, obs: Seq<Aabb>) -> bool {
    forall|j: int| 0 <= j < obs.len() ==> !covers(#[trigger] obs[j], 1, p.x as int, p.y as int)
}

spec fn collision_free(a: Pt, b: Pt, obs: Seq<Aabb>) -> bool {
    forall|den: int, t: int, px: int, py: int, j: int|
        #[trigger] on_segment(a, b, den, t, px, py) && 0 <= j < obs.len()
            ==> !covers(#[trigger] obs[j], den, px, py)
}
// END SPEC

/* SKELETON · edge_ok_is_collision_free
  1. Unfold collision_free: an assert forall over den, t, px, py, j with the hypothesis
     on_segment(a, b, den, t, px, py) && 0 <= j < obs.len(). Copy the statement and its two
     triggers from collision_free, with `implies` for `==>`.                                   R3
  2. Inside, per axis: px lies between den * (the smaller end) and den * (the larger end), which
     are den times the two sides of bbox(a, b). The milestone lemma_between says it for one axis;
     call it for x and for y.
  3. By contradiction: suppose obs[j] covers the point. Now den * (one box's min) <= px <=
     den * (the other box's max). Cancel den: one inequality without den. Two boxes, two axes:
     four of them, and together they are overlaps(bbox(a, b), obs[j]), which edge_ok
     excludes.                                                                             R2, W1
  lemma_between: a `by (nonlinear_arith)` assert proves both ends of the chain at once, but the
  assert itself must say which of u and v is the larger one. Either write one assert per case, with
  the case in its `requires`, or assert the implication with the case on its left.             R1
  Checkpoints (measured on the solution; try them on a copy of it with tools/check-file <copy>).
  Without step 1: "postcondition not satisfied" on collision_free(a, b, obs). Without a call of
  step 2: "requires not satisfied" on the cancelling asserts of that axis. Without step 3's
  assumption, that is, the asserts outside `if covers(…) { … }`: "requires not satisfied" too.
  Without one of the four cancelled facts: "assertion failed" on the assert forall, which does not
  say which one. Write `assert(overlaps(bbox(a, b), obs[j]));` as the last line of the `if` to see
  the missing comparison marked ✘. In lemma_between, without one case: "postcondition not
  satisfied" on that case's `ensures`. When an assert claims the bare chain (no implication) and its
  `requires` lacks the case fact: "assertion failed", also inside `if u <= v { … }`.
*/
// BEGIN SPEC
proof fn edge_ok_is_collision_free(a: Pt, b: Pt, obs: Seq<Aabb>)
    requires
        edge_ok(a, b, obs),
    ensures
        collision_free(a, b, obs),
// END SPEC
{
    assert forall|den: int, t: int, px: int, py: int, j: int|
        #[trigger] on_segment(a, b, den, t, px, py) && 0 <= j < obs.len()
            implies !covers(#[trigger] obs[j], den, px, py) by {
        let c = bbox(a, b);
        let o = obs[j];
        lemma_between(den, t, a.x as int, b.x as int);
        lemma_between(den, t, a.y as int, b.y as int);
        if covers(o, den, px, py) {
            assert(c.min_x <= o.max_x) by (nonlinear_arith)
                requires den > 0, den * c.min_x <= px, px <= den * o.max_x;
            assert(o.min_x <= c.max_x) by (nonlinear_arith)
                requires den > 0, den * o.min_x <= px, px <= den * c.max_x;
            assert(c.min_y <= o.max_y) by (nonlinear_arith)
                requires den > 0, den * c.min_y <= py, py <= den * o.max_y;
            assert(o.min_y <= c.max_y) by (nonlinear_arith)
                requires den > 0, den * o.min_y <= py, py <= den * c.max_y;
        }
    }
}

// MILESTONE (optional: change or delete)
// One coordinate of a point of the segment lies between the end points' coordinates (scaled by den).
proof fn lemma_between(den: int, t: int, u: int, v: int)
    requires
        den > 0,
        0 <= t <= den,
    ensures
        u <= v ==> den * u <= (den - t) * u + t * v <= den * v,
        v <= u ==> den * v <= (den - t) * u + t * v <= den * u,
{
    if u <= v {
        assert(den * u <= (den - t) * u + t * v <= den * v) by (nonlinear_arith)
            requires 0 <= t <= den, u <= v;
    }
    if v <= u {
        assert(den * v <= (den - t) * u + t * v <= den * u) by (nonlinear_arith)
            requires 0 <= t <= den, v <= u;
    }
}

// MILESTONE (optional: change or delete)
// The planner's edge check as exec code.
fn check_edge(a: Pt, b: Pt, obs: &Vec<Aabb>) -> (r: bool)
    requires
        in_range(a),
        in_range(b),
    ensures
        r <==> edge_ok(a, b, obs@),
{
    let dx = b.x - a.x;
    let dy = b.y - a.y;
    if dx < -STEP || dx > STEP || dy < -STEP || dy > STEP {
        return false;
    }
    let c = Aabb {
        min_x: if a.x <= b.x { a.x } else { b.x },
        min_y: if a.y <= b.y { a.y } else { b.y },
        max_x: if a.x <= b.x { b.x } else { a.x },
        max_y: if a.y <= b.y { b.y } else { a.y },
    };
    for j in 0..obs.len()
        invariant
            c == bbox(a, b),
            forall|k: int| 0 <= k < j ==> !overlaps(c, #[trigger] obs[k]),
    {
        let o = obs[j];
        if c.min_x <= o.max_x && o.min_x <= c.max_x && c.min_y <= o.max_y && o.min_y <= c.max_y {
            return false;
        }
    }
    true
}

// MILESTONE (optional: change or delete)
// v back to front.
fn reversed(v: &Vec<Pt>) -> (r: Vec<Pt>)
    ensures
        r.len() == v.len(),
        forall|k: int| 0 <= k < v.len() ==> #[trigger] r[k] == v[v.len() - 1 - k],
{
    let mut r: Vec<Pt> = Vec::new();
    for i in 0..v.len()
        invariant
            r.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] r[k] == v[v.len() - 1 - k],
    {
        r.push(v[v.len() - 1 - i]);
    }
    r
}

impl Tree {
    /* SKELETON · wf
      The creative step. Do it together with path_to and extend: each line below is a question that
      one of them asks, and its answer is a conjunct. A `forall` about stored parents is best used at
      parent[k]: put the #[trigger] there, as `sound` in R5 does with boss[e].                R5, R6
      a. path_to reads parent at an index known only to be below nodes.len(). Is that safe?
      b. The walk goes from k to parent[k]. Why does it stay inside the tree, and why does it end?
         Mind the root: a fact that new cannot establish for index 0 must not be claimed there.
      c. The path's steps must be checked edges. Which pair of nodes does parent[k] speak about, and
         in which order?
      d. The path's points must be free, also for the path of the root alone, which has no edge.
      e. extend's edge check subtracts coordinates of an old node. Why does that fit in i32?
         (If you widen to i64 first, you do not need this one.)
      Checkpoints (measured on the solution). wf left as true: extend and path_to fail. wf false:
      "postcondition not satisfied" on `r.wf()` in new. Without a: "precondition not satisfied" at
      every read of parent in path_to. Without b: "invariant not satisfied at end of loop body" on
      `cur < self.nodes.len()`, and "precondition not satisfied" at the push in the loop; with only
      "stays inside the tree": "decreases not satisfied at end of loop". Claimed for index 0 too:
      `r.wf()` in new. Without a, and without b, extend also fails on `final(self).wf()`: conjuncts
      can need each other. Without c: "invariant not satisfied at end of loop body" on the
      neighbours invariant. Without d, or with d for the root only: "invariant not satisfied before
      loop" on the free-points invariant. Without e: "precondition not satisfied" at the call of
      check_edge, `in_range(tmp%) ✘`. With the #[trigger] of b and c on `self.nodes[k]` instead of
      `self.parent[k]`: extend fails on `final(self).wf()`. With it on the edge_ok term: extend fails
      there too, and path_to fails at its loop, as if b were missing. With no #[trigger] at all,
      Verus picks triggers itself, and the solution verifies.
    */
// BEGIN SPEC
    spec fn wf(&self) -> bool
// END SPEC
    {
        &&& self.parent.len() == self.nodes.len()
        &&& forall|k: int|
            0 <= k < self.nodes.len() ==> in_range(#[trigger] self.nodes[k]) && node_free(self.nodes[k], self.obs@)
        &&& forall|k: int|
            0 < k < self.nodes.len() ==> #[trigger] self.parent[k] < k
                && edge_ok(self.nodes[self.parent[k] as int], self.nodes[k], self.obs@)
    }

    /* SKELETON · new
      1. Two Vecs with one entry each. parent[0] is never read, so any number will do, but the
         entry must exist.                                                                      R5
      2. Nothing to prove by hand: `requires` gives what wf says about the root.
      Checkpoint (measured on the solution). Without the parent entry: "postcondition not
      satisfied" on `r.wf()`, ✘ on the equality of the two lengths.
    */
// BEGIN SPEC
    fn new(root: Pt, obs: Vec<Aabb>) -> (r: Tree)
        requires
            in_range(root),
            node_free(root, obs@),
        ensures
            r.wf(),
            r.nodes@ == seq![root],
            r.obs@ == obs@,
// END SPEC
    {
        let mut nodes: Vec<Pt> = Vec::new();
        nodes.push(root);
        let mut parent: Vec<usize> = Vec::new();
        parent.push(0);
        Tree { nodes, parent, obs }
    }

    /* SKELETON · extend
      1. Refuse (return false, nothing changed) when near is not a node, and when the edge from
         node near to q fails the check: the milestone check_edge.
      2. Otherwise grow both Vecs and return true. That wf holds again needs no step: the new
         entry's conjuncts come from the check, and old entries keep theirs because push changes
         none of them.                                                                          R5
      check_edge: subtract, compare with STEP, return false when too far. Then compute the bounding
      box once and look for an obstacle that overlaps it; return false at the first one. The
      invariant says what the local box is, and that the obstacles seen so far do not overlap
      it.                                                                                      R4
      Checkpoints (measured on the solution). Without the test of near: "postcondition not
      satisfied" on `final(self).wf()`, and "precondition not satisfied" twice on the line that calls
      check_edge: at `self.nodes[near]` and at the call. Without the parent push: "postcondition not
      satisfied" on `final(self).wf()` and on the `added ==> …` clause. In check_edge, without one
      invariant: "postcondition not satisfied" on `r <==> edge_ok(…)`, at `return false` when the
      box's meaning is missing, at the last `true` when the forall is.
    */
// BEGIN SPEC
    fn extend(&mut self, near: usize, q: Pt) -> (added: bool)
        requires
            old(self).wf(),
            in_range(q),
        ensures
            final(self).wf(),
            final(self).obs@ == old(self).obs@,
            added <==> near < old(self).nodes.len()
                && edge_ok(old(self).nodes[near as int], q, old(self).obs@),
            added ==> final(self).nodes@ == old(self).nodes@.push(q)
                && final(self).parent@ == old(self).parent@.push(near),
            !added ==> final(self).nodes@ == old(self).nodes@
                && final(self).parent@ == old(self).parent@,
// END SPEC
    {
        if near >= self.nodes.len() || !check_edge(self.nodes[near], q, &self.obs) {
            return false;
        }
        self.nodes.push(q);
        self.parent.push(near);
        true
    }

    /* SKELETON · path_to
      1. A new Vec with node i, and an index cur, at i.
      2. While cur is not the root: go to the parent and push that node.                        R6
         Invariants: wf (its facts are read at every step) and the range of cur; up is not empty;
         what its first entry is; what its last entry is, in terms of cur; every entry is free;
         every pair of neighbours is a checked edge. Mind the direction: up runs from child to
         parent, and edge_ok wants the parent first.                                           R7
      3. up runs from node i to the root and the contract wants the other order: the milestone
         reversed. Its entries are given by an index formula, and the facts about neighbours
         follow from it without a step.                                                        R8
      4. Checked edges are collision-free: call edge_ok_is_collision_free for every pair of
         neighbours of the result.                                                             W2
      reversed: push v's entries from the last to the first. The invariant is the `ensures` with
      the bound on k cut down to i (the index formula keeps v.len()), plus the length of r.    R8
      Checkpoints (measured on the solution, with "read parent, then push" and with the push
      first; both give the same clauses). Without wf or the range of cur: "precondition not
      satisfied" on both lines of the body. Without "up is not empty": "postcondition not
      satisfied" on `p.len() >= 1` and `p[0] == …`, and "invariant not satisfied at end of loop
      body" on the first entry. Without the fact about the first entry: "postcondition not
      satisfied" on `p@.last() == …`. Without the one about the last entry: the same on `p[0] ==
      …`, and "invariant not satisfied at end of loop body" on the neighbours. Without the
      neighbours: "postcondition not satisfied" on the edge_ok clause, and "precondition not
      satisfied" at step 4's lemma call. Without step 3: "postcondition not satisfied" on `p[0] ==
      …` and `p@.last() == …`. Without step 4: "postcondition not satisfied" on the collision_free
      clause. "Every entry is free" is the exception: the solution still verifies without that
      invariant, because wf says that every node is free and a checked edge implies it as well.
      In reversed, without the length of r: "postcondition not satisfied" on `r.len() == v.len()`,
      and "invariant not satisfied at end of loop body" on the forall. Without the forall:
      "postcondition not satisfied" on the forall. A `note: recommendation not met` beside any of
      these errors is not a second error.
    */
// BEGIN SPEC
    fn path_to(&self, i: usize) -> (p: Vec<Pt>)
        requires
            self.wf(),
            i < self.nodes.len(),
        ensures
            p.len() >= 1,
            p[0] == self.nodes[0],
            p@.last() == self.nodes[i as int],
            forall|k: int| 0 <= k < p.len() ==> node_free(#[trigger] p[k], self.obs@),
            forall|k: int| 0 <= k < p.len() - 1 ==> edge_ok(#[trigger] p[k], p[k + 1], self.obs@),
            forall|k: int| 0 <= k < p.len() - 1 ==> collision_free(#[trigger] p[k], p[k + 1], self.obs@),
// END SPEC
    {
        let mut up: Vec<Pt> = Vec::new();
        up.push(self.nodes[i]);
        let mut cur = i;
        while cur != 0
            invariant
                self.wf(),
                cur < self.nodes.len(),
                up.len() >= 1,
                up[0] == self.nodes[i as int],
                up@.last() == self.nodes[cur as int],
                forall|k: int| 0 <= k < up.len() ==> node_free(#[trigger] up[k], self.obs@),
                forall|k: int| 0 < k < up.len() ==> edge_ok(#[trigger] up[k], up[k - 1], self.obs@),
            decreases cur,
        {
            cur = self.parent[cur];
            up.push(self.nodes[cur]);
        }
        let p = reversed(&up);
        assert forall|k: int| 0 <= k < p.len() - 1 implies collision_free(#[trigger] p[k], p[k + 1], self.obs@) by {
            edge_ok_is_collision_free(p[k], p[k + 1], self.obs@);
        }
        p
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start with wf and path_to: write the loop, let Verus ask for facts about the tree, and add each
    one to wf (R5, R6). Then see whether new and extend can still establish it. The geometry lemma
    is separate: a point of the segment is inside the bounding box, so an obstacle that covers it
    overlaps the box (W1).
H2. wf: equal lengths; for every node, in_range and node_free; for every node k > 0, parent[k] < k
    and the edge from its parent is checked. path_to: collect nodes from i up to the root (R6, R7),
    reverse (R8), then an assert forall that calls edge_ok_is_collision_free (W2). The lemma: an
    assert forall (R3) with two lemma_between calls and four cancellations of den (R2).
    lemma_between: `if u <= v { … }` and `if v <= u { … }`, one nonlinear assert in each (R1).
H3. wf's last conjunct:
        forall|k: int| 0 < k < self.nodes.len() ==> #[trigger] self.parent[k] < k
            && edge_ok(self.nodes[self.parent[k] as int], self.nodes[k], self.obs@)
    path_to's invariants on up: up[0] == self.nodes[i as int], up@.last() == self.nodes[cur as int],
        forall|k: int| 0 < k < up.len() ==> edge_ok(#[trigger] up[k], up[k - 1], self.obs@)
    one cancellation (c = bbox(a, b), o = obs[j]):
        assert(c.min_x <= o.max_x) by (nonlinear_arith)
            requires den > 0, den * c.min_x <= px, px <= den * o.max_x;
    lemma_between, first case:
        assert(den * u <= (den - t) * u + t * v <= den * v) by (nonlinear_arith)
            requires 0 <= t <= den, u <= v;
*/
