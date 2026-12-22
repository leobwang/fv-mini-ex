// H147 | tf2 lookup in a static transform tree | 45-90 min | SE(2) quarter-turn transforms, exec struct with a spec view, recursive spec fn over a parent array, leaf-to-root walk invariant, i64 bound per step, induction with a changing argument, instantiating a forall at chosen points
// GOAL
//   A robot's sensors each measure in their own coordinate frame. The ROS 2 library tf2 keeps the
//   frames in a tree and answers "how do I turn source-frame coordinates into target-frame
//   coordinates?" (BufferCore::lookupTransform(target_frame, source_frame, time)). Write that
//   lookup. Subset modeled: a static tree (no timestamps, no interpolation), 2-D, rotations in
//   quarter turns only, frames named by index. Added here: a parent has a smaller index than its
//   child, and there are at most 64 frames. Lengths are in mm, x points right and y up,
//   and turns are counter-clockwise: one quarter turn, rot_ccw, takes (1, 0) to (0, 1). (Its
//   `pub open` concerns other modules only: in this file it reads like a plain spec fn.)
//   A transform T2 { r, tx, ty } turns a point by r quarter turns (r in 0..4), then shifts it by
//   (tx, ty): apply(t, p) = rot(t.r, p) + (tx, ty). ident() changes nothing, compose(a, b) applies
//   b first and then a, inv(t) undoes t. Tf is the machine version of T2, and t@ is its T2.
//   within(t, k): t.r is in 0..4, and tx and ty are at most k * 2^20 mm in size, k * 0x10_0000.
//   tree.tf[i] takes coordinates in frame i to coordinates in its parent frame tree.parent[i].
//   Frame 0 is the root (entry 0 of both Vecs is unused). wf(tree): the Vecs have equal length, at
//   most 64, parents have smaller indices, and every tf[i] is within(…, 1).
//   to_root(tree, i) is the one transform from frame i to frame 0. in_root(tree, i, p) moves the
//   point p from frame i to frame 0 edge by edge, without composing anything.
//   Three parts:
//     lookup             return the transform from frame source to frame target
//     lookup_same_point  it is right: p in frame source and its image in frame target are the same
//                        point of the root frame
//     lookup_unique      nothing else is right: a transform with that property for every p is the
//                        one lookup returns
//   Example: frame 1 (a camera) has tf {r: 1, tx: 100, ty: 0}, frame 2 (a lidar) has
//   {r: 0, tx: 0, ty: 50}, both with parent 0. The camera's point (10, 0) is (100, 10) in the root
//   and (100, -40) for the lidar. lookup with target 2 and source 1 returns {r: 1, tx: 100, ty: -50}.
//
// GUIDE
//   Entries R1–R8 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used. The first one
//   also plans three of the four milestones at the end of the file.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub open spec fn rot_ccw(v: (int, int)) -> (int, int) { (-v.1, v.0) }

struct T2 { r: int, tx: int, ty: int }

spec fn rot(r: int, v: (int, int)) -> (int, int) {
    if r == 0 {
        v
    } else if r == 1 {
        rot_ccw(v)
    } else if r == 2 {
        rot_ccw(rot_ccw(v))
    } else {
        rot_ccw(rot_ccw(rot_ccw(v)))
    }
}

spec fn apply(t: T2, p: (int, int)) -> (int, int) {
    let q = rot(t.r, p);
    (q.0 + t.tx, q.1 + t.ty)
}

spec fn ident() -> T2 { T2 { r: 0, tx: 0, ty: 0 } }

// b first, then a
spec fn compose(a: T2, b: T2) -> T2 {
    let q = apply(a, (b.tx, b.ty));
    T2 { r: (a.r + b.r) % 4, tx: q.0, ty: q.1 }
}

spec fn inv(t: T2) -> T2 {
    let r = (4 - t.r) % 4;
    let q = rot(r, (-t.tx, -t.ty));
    T2 { r, tx: q.0, ty: q.1 }
}

struct Tf { r: u8, tx: i64, ty: i64 }

impl Tf {
    spec fn view(&self) -> T2 { T2 { r: self.r as int, tx: self.tx as int, ty: self.ty as int } }
}

spec fn within(t: Tf, k: int) -> bool {
    &&& t.r < 4
    &&& -0x10_0000 * k <= t.tx <= 0x10_0000 * k
    &&& -0x10_0000 * k <= t.ty <= 0x10_0000 * k
}

struct Tree { tf: Vec<Tf>, parent: Vec<usize> }

spec fn wf(tree: Tree) -> bool {
    &&& tree.tf.len() <= 64
    &&& tree.parent.len() == tree.tf.len()
    &&& forall|i: int| 0 < i < tree.tf.len() ==> #[trigger] tree.parent[i] < i
    &&& forall|i: int| 0 <= i < tree.tf.len() ==> within(#[trigger] tree.tf[i], 1)
}

spec fn to_root(tree: Tree, i: int) -> T2
    decreases i,
{
    if 0 < i < tree.tf.len() && tree.parent[i] < i {
        compose(to_root(tree, tree.parent[i] as int), tree.tf[i]@)
    } else {
        ident()
    }
}

spec fn in_root(tree: Tree, i: int, p: (int, int)) -> (int, int)
    decreases i,
{
    if 0 < i < tree.tf.len() && tree.parent[i] < i {
        in_root(tree, tree.parent[i] as int, apply(tree.tf[i]@, p))
    } else {
        p
    }
}
// END SPEC

/* SKELETON · lookup
  A. The three exec milestones at the end of the file first; lookup is then a few calls.
     compose_exec, inv_exec: exec code cannot call rot, so write out its four cases for the
       coordinates, one branch per quarter turn: work out on paper where each case sends (x, y).
       Read the spec for the order: compose turns b's shift by a.r and then adds a's shift; inv
       turns the negated shift by the new r. No proof is needed.                          R1, R2
     to_root_exec: start at cur = i with the transform that changes nothing, and walk
       `while cur != 0` along tree.parent, taking in the edge tree.tf[cur] at each step. Decide on
       which side of the collected transform the new edge belongs (R3: order matters).
       Invariants, and decreases cur:
         wf(*tree)                         restated from `requires`                           R5
         … <= i < …                        the range of cur, for the two Vec reads            R5
         to_root(*tree, i as int) == …     the start's transform, put together from cur's
                                           transform and the collected one               R4, R5
         within(…, …)                      a bound on the collected transform, growing with the
                                           steps taken. W1 counts the steps in a ghost
                                           variable; cur and i alone can also say it.          R6
       After the loop, cur == 0 and the invariants are the postconditions: nothing to add.
  B. lookup: both frames up to the root, then down to the target: a point goes from source to the
     root, and from there to target, which is one of the two walks undone.                    R3
  Checkpoints.
  - compose_exec with a wrong sign, or inv_exec that negates the shift without turning it:
    "postcondition not satisfied" on `r@ == …`, `✘` on .tx or .ty (or both). Without `% 4` in the
    result's r: `✘` on .r.
  - to_root_exec with the new edge on the wrong side, or with cur moved up before the edge is read:
    "invariant not satisfied at end of loop body" on the `to_root(…) == …` line.
  - Without the `to_root(…) == …` invariant: "postcondition not satisfied" on
    `t@ == to_root(*tree, i as int)`.
  - Without the within invariant: "precondition not satisfied" at the compose_exec call and
    "postcondition not satisfied" on both clauses. With the constant bound within(acc, 64):
    "invariant not satisfied at end of loop body" on that line.
  - Without wf: "precondition not satisfied" at the compose_exec call and at the read
    tree.parent[cur]. When the body reads tree.parent[cur] before tree.tf[cur], also "invariant not
    satisfied at end of loop body" on the range. Without the whole range line, or without its right
    half: "precondition not satisfied" at the compose_exec call and at both Vec reads, in either
    order. Without the left half alone: no error, because W1's bound, or the same bound in cur and
    i, already says it. For each of these errors a note says "not all errors may have been
    reported": Verus lists only the first failures of a loop.
  - lookup with the wrong walk undone, or with the two factors swapped: "postcondition not
    satisfied". Subtracting the two shifts and the two turns: the same, `✘` on .tx and .ty.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn lookup(tree: &Tree, target: usize, source: usize) -> (t: Tf)
    requires
        wf(*tree),
        target < tree.tf.len(),
        source < tree.tf.len(),
    ensures
        t@ == compose(inv(to_root(*tree, target as int)), to_root(*tree, source as int)),
// END SPEC
{
    let to = to_root_exec(tree, target);
    let from = to_root_exec(tree, source);
    compose_exec(&inv_exec(&to), &from)
}

/* SKELETON · lookup_same_point
  1. The milestone lemma_in_root first: moving a point edge by edge is applying to_root once. It is
     an induction towards the root: decreases i, and for i > 0 one call for the parent. The point
     of that call is not p: read off the body of in_root which point it passes on.         R4, R7
  2. The goal has two in_root terms. Call the milestone once for each, with that term's own frame
     and point. What remains is a law about apply, compose and inv: no proof is needed.        R3
  Checkpoints. lemma_in_root without its call, or with the call at p: "postcondition not satisfied".
  Without the test i > 0: "could not prove termination" and "precondition not satisfied" at the
  call. Without the decreases line: "recursive function must have a decreases clause". Here,
  without either of the two calls: "postcondition not satisfied".
*/
// BEGIN SPEC
proof fn lookup_same_point(tree: Tree, target: int, source: int, t: T2, p: (int, int))
    requires
        wf(tree),
        0 <= target < tree.tf.len(),
        0 <= source < tree.tf.len(),
        t == compose(inv(to_root(tree, target)), to_root(tree, source)),
    ensures
        in_root(tree, target, apply(t, p)) == in_root(tree, source, p),
// END SPEC
{
    lemma_in_root(tree, target, apply(t, p));
    lemma_in_root(tree, source, p);
}

/* SKELETON · lookup_unique
  1. The forall in `requires` holds for every point, but the verifier uses it only at points whose
     in_root term appears. You choose the points: few are enough. Which points settle t.tx and
     t.ty, and which one more settles t.r?                                                     R8
  2. At each chosen point, turn both sides of the forall's equation into apply terms, as in
     lookup_same_point. The calls also mention the forall's trigger term.                       R7
  Checkpoints. With no step: "postcondition not satisfied", `✘` on all three fields. With a single
  point, whichever it is, or without any one of the calls: the same error, `✘` on .r only. The `✔`
  on .tx and .ty is then no proof: the tree checks them as if .r were equal. To see what a point
  really settles, assert the equation for one field, such as t.tx.
*/
// BEGIN SPEC
proof fn lookup_unique(tree: Tree, target: int, source: int, t: T2)
    requires
        wf(tree),
        0 <= target < tree.tf.len(),
        0 <= source < tree.tf.len(),
        0 <= t.r < 4,
        forall|p: (int, int)| #[trigger] in_root(tree, target, apply(t, p)) == in_root(tree, source, p),
    ensures
        t == compose(inv(to_root(tree, target)), to_root(tree, source)),
// END SPEC
{
    // WHY two points: (0, 0) settles the shift, and then (1, 0) settles the turn.
    lemma_in_root(tree, target, apply(t, (0, 0)));
    lemma_in_root(tree, source, (0, 0));
    lemma_in_root(tree, target, apply(t, (1, 0)));
    lemma_in_root(tree, source, (1, 0));
}

// MILESTONE (optional: change or delete)
// compose on machine integers. 64 is the largest number of frames, so the bounds are generous.
fn compose_exec(a: &Tf, b: &Tf) -> (r: Tf)
    requires
        within(*a, 64),
        within(*b, 64),
    ensures
        r@ == compose(a@, b@),
{
    let (x, y) = if a.r == 0 {
        (b.tx, b.ty)
    } else if a.r == 1 {
        (-b.ty, b.tx)
    } else if a.r == 2 {
        (-b.tx, -b.ty)
    } else {
        (b.ty, -b.tx)
    };
    Tf { r: (a.r + b.r) % 4, tx: x + a.tx, ty: y + a.ty }
}

// MILESTONE (optional: change or delete)
// inv on machine integers.
fn inv_exec(t: &Tf) -> (r: Tf)
    requires
        within(*t, 64),
    ensures
        r@ == inv(t@),
{
    let (x, y) = if t.r == 0 {
        (-t.tx, -t.ty)
    } else if t.r == 1 {
        (-t.ty, t.tx)
    } else if t.r == 2 {
        (t.tx, t.ty)
    } else {
        (t.ty, -t.tx)
    };
    Tf { r: (4 - t.r) % 4, tx: x, ty: y }
}

// MILESTONE (optional: change or delete)
// The walk from frame i up to the root.
fn to_root_exec(tree: &Tree, i: usize) -> (t: Tf)
    requires
        wf(*tree),
        i < tree.tf.len(),
    ensures
        t@ == to_root(*tree, i as int),
        within(t, 64),
{
    let mut acc = Tf { r: 0, tx: 0, ty: 0 };
    let mut cur = i;
    while cur != 0
        invariant
            wf(*tree),
            cur <= i < tree.tf.len(),
            to_root(*tree, i as int) == compose(to_root(*tree, cur as int), acc@),
            // WHY i - cur: every step lowers cur by at least 1, so it counts the steps from above.
            within(acc, i - cur),
        decreases cur,
    {
        acc = compose_exec(&tree.tf[cur], &acc);
        cur = tree.parent[cur];
    }
    acc
}

// MILESTONE (optional: change or delete)
// Edge by edge or in one transform: the same point of the root frame.
proof fn lemma_in_root(tree: Tree, i: int, p: (int, int))
    requires
        wf(tree),
        0 <= i < tree.tf.len(),
    ensures
        in_root(tree, i, p) == apply(to_root(tree, i), p),
    decreases i,
{
    if i > 0 {
        lemma_in_root(tree, tree.parent[i] as int, apply(tree.tf[i]@, p));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. lookup: walk both frames to the root (to_root_exec), undo the target's walk, compose. The walk
    keeps "the start's transform = cur's transform, after the collected one" (R5, W1). The proofs:
    lemma_in_root links the two recursive spec fns by induction (R7), and two points determine a
    transform (R8).
H2. to_root_exec: a new edge is applied after everything collected so far, so it is the first
    argument of compose_exec. to_root(i) is compose of cur's to_root and the collected transform
    (R5), and a step adds at most 2^20 to each coordinate while cur drops by at least 1 (R6), so
    the difference i - cur is enough steps. A quarter turn sends (x, y) to (-y, x) (R2).
    lemma_in_root: the call is for the parent, at the point moved by edge i (R7).
    lookup_unique: use the points (0, 0) and (1, 0) (R8).
H3. to_root_exec: while cur != 0
        invariant wf(*tree), cur <= i < tree.tf.len(),
            to_root(*tree, i as int) == compose(to_root(*tree, cur as int), acc@),
            within(acc, i - cur),
        decreases cur,
      body: acc = compose_exec(&tree.tf[cur], &acc); cur = tree.parent[cur];
    lookup: compose_exec of (inv_exec of the target's walk) and the source's walk.
    lemma_in_root: decreases i, if i > 0 {
        lemma_in_root(tree, tree.parent[i] as int, apply(tree.tf[i]@, p)); }
    lookup_unique: lemma_in_root(tree, target, apply(t, (0, 0))); lemma_in_root(tree, source, (0, 0));
        and the same two calls with (1, 0).
*/
