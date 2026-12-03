// H021 | Treap: delete by join, and unique representation | 30-60 min | datatype, set of pairs, two orders in one invariant, rotations, join by priority, lemma call in a function body, uniqueness by induction
// GOAL
//   A treap is a binary tree Node(left, key, prio, right) of (key, priority) pairs; Pairs(t) is
//   the set of t's pairs. IsTreap(t): at every node, every key in the left subtree is < key and
//   every key in the right one is > key (a search tree on keys, compared against the whole
//   subtree), and each child that is a Node has a prio > the node's prio (a min-heap on
//   priorities, compared only between a parent and its children). DistinctPrio(s): no two pairs
//   of the set s share a priority. Fresh(t, k, p): no pair of t has key k or priority p.
//   Write Insert(t, k, p) and Delete(t, k) (remove the pair with key k by joining its two
//   subtrees). Then prove that a treap is determined by its set of pairs (Unique), so that
//   Delete undoes Insert and two Inserts commute. Unique, DeleteInsert and the milestone
//   RootMinPrio carry {:induction false}, which stops Dafny from proving them by an induction of
//   its own (in Unique, from making the two calls on the subtrees for you).
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each function and lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Insert
  1. Milestone first: RootMinPrio(t), after Insert's body. IsTreap compares a priority only with
     the children's, and RootMinPrio turns that into a fact about the whole tree: every pair of
     t other than the root pair (t.key, t.prio) has a larger priority. Induction on t: call
     RootMinPrio on each child that is a Node, each call under its own guard,
     `if t.left.Node? { … }` and `if t.right.Node? { … }` (R1's shape, twice).                R1
  2. Insert(Leaf, k, p) is the one-node treap. At t = Node(l, x, xp, r), call RootMinPrio(t)
     first, before the `if` on k: the ensures IsTreap needs "every pair of l and of r has a
     priority > xp", which the local order alone does not give.                               R2
  3. k < x: insert into l. The result is never a Leaf, so a match on it needs only the Node
     case. If its root's priority is below xp, the new pair rose to the top of l and must go
     above x: rotate right (that root becomes the root of the result, and x, with r, becomes its
     right child, taking over that root's old right subtree). Otherwise keep the new subtree
     as x's left child. k > x: the mirror image. k == x cannot happen: Fresh says t has no pair
     with key k.                                                                              R2
  4. No other step. Pairs of every case, and the key order after a rotation, follow by
     themselves from the recursive call's ensures.
  Checkpoints. Without the RootMinPrio(t) call: four errors "a postcondition could not be
  proved on this return path" on `ensures IsTreap(Insert(t, k, p))`, one at each of the four
  results (two rotations, two keeps), with related locations in IsTreap's body
  (`IsTreap(l) && IsTreap(r)`, `l.Node? ==> p < l.prio`, `r.Node? ==> p < r.prio`). In
  RootMinPrio, without either guarded call: the same message on RootMinPrio's ensures. A call
  without its guard: "a precondition for this call could not be proved", related location
  `requires IsTreap(t) && t.Node?`.
*/

// BEGIN SPEC
datatype Treap = Leaf | Node(left: Treap, key: int, prio: int, right: Treap)

ghost function Pairs(t: Treap): set<(int, int)>
{
  match t
  case Leaf => {}
  case Node(l, k, p, r) => Pairs(l) + {(k, p)} + Pairs(r)
}

ghost predicate IsTreap(t: Treap)
{
  match t
  case Leaf => true
  case Node(l, k, p, r) =>
    IsTreap(l) && IsTreap(r)
    && (forall q :: q in Pairs(l) ==> q.0 < k)
    && (forall q :: q in Pairs(r) ==> q.0 > k)
    && (l.Node? ==> p < l.prio)
    && (r.Node? ==> p < r.prio)
}

ghost predicate DistinctPrio(s: set<(int, int)>)
{
  forall a, b :: a in s && b in s && a.1 == b.1 ==> a == b
}

ghost predicate Fresh(t: Treap, k: int, p: int)
{
  forall q :: q in Pairs(t) ==> q.0 != k && q.1 != p
}

function Insert(t: Treap, k: int, p: int): Treap
  requires IsTreap(t) && Fresh(t, k, p)
  ensures IsTreap(Insert(t, k, p))
  ensures Pairs(Insert(t, k, p)) == Pairs(t) + {(k, p)}
// END SPEC
{
  match t
  case Leaf => Node(Leaf, k, p, Leaf)
  case Node(l, x, xp, r) =>
    // WHY: the local order says nothing about the pairs deeper in l and r; this call does.
    RootMinPrio(t);
    if k < x then
      match Insert(l, k, p)
      case Node(a, y, yp, b) =>
        if yp < xp then Node(a, y, yp, Node(b, x, xp, r))
        else Node(Node(a, y, yp, b), x, xp, r)
    else
      match Insert(r, k, p)
      case Node(a, y, yp, b) =>
        if yp < xp then Node(Node(l, x, xp, a), y, yp, b)
        else Node(l, x, xp, Node(a, y, yp, b))
}

// MILESTONE (optional: change or delete)
lemma {:induction false} RootMinPrio(t: Treap)
  requires IsTreap(t) && t.Node?
  ensures forall q :: q in Pairs(t) && q != (t.key, t.prio) ==> t.prio < q.1
{
  if t.left.Node? {
    RootMinPrio(t.left);
  }
  if t.right.Node? {
    RootMinPrio(t.right);
  }
}

/* SKELETON · Delete
  1. Milestone first: Join(a, b), after Delete's body: one treap from two whose keys are all
     smaller in a than in b. Match on the pair (a, b) (R3): a Leaf on either side gives the
     other tree. Two Nodes: the root with the smaller priority stays on top and keeps its outer
     subtree (the one away from the other tree); its inner subtree is joined with the other
     tree, keeping the key order of the two arguments. No decreases clause: each call makes one
     argument smaller, with the other unchanged, and Dafny's default order on (a, b) covers
     both. No proof step either: the ensures follow by themselves.                            R3
  2. Delete: descend by key as in a search tree, rebuilding the path with the result of the
     recursive call. At the node with key k, return Join of its two subtrees. A Leaf has
     nothing to remove. The requires of the calls (a treap, distinct priorities, keys of the
     left subtree below those of the right) and the set comprehension in the ensures follow
     by themselves.                                                                           R4
  Checkpoints. Join comparing the wrong way (a's root on top when ap > bp): two errors "a
  postcondition could not be proved on this return path" on `ensures IsTreap(Join(a, b))`, one
  per recursive case, related locations `r.Node? ==> p < r.prio` and `l.Node? ==> p < l.prio`.
  Join without its DistinctPrio requires: three errors, all at the result where b's root
  stays on top, which is where two equal priorities land: two of the same postcondition
  message and "function precondition could not be proved" at its recursive call. Delete
  joining the two subtrees in the wrong order: "function precondition could not be proved" at
  that call, related location Join's requires on the keys (`u.0 < v.0`).
*/

// BEGIN SPEC
function Delete(t: Treap, k: int): Treap
  requires IsTreap(t) && DistinctPrio(Pairs(t))
  ensures IsTreap(Delete(t, k))
  ensures Pairs(Delete(t, k)) == set q | q in Pairs(t) && q.0 != k
// END SPEC
{
  match t
  case Leaf => Leaf
  case Node(l, x, xp, r) =>
    if k < x then Node(Delete(l, k), x, xp, r)
    else if k > x then Node(l, x, xp, Delete(r, k))
    else Join(l, r)
}

// MILESTONE (optional: change or delete)
function Join(a: Treap, b: Treap): Treap
  requires IsTreap(a) && IsTreap(b) && DistinctPrio(Pairs(a) + Pairs(b))
  requires forall u, v :: u in Pairs(a) && v in Pairs(b) ==> u.0 < v.0
  ensures IsTreap(Join(a, b))
  ensures Pairs(Join(a, b)) == Pairs(a) + Pairs(b)
{
  match (a, b)
  case (Leaf, _) => b
  case (_, Leaf) => a
  case (Node(al, ak, ap, ar), Node(bl, bk, bp, br)) =>
    if ap < bp then Node(al, ak, ap, Join(ar, b))
    else Node(Join(a, bl), bk, bp, br)
}

/* SKELETON · Unique
  1. Induction on t1. A Leaf t1 has no pairs, so neither has t2, and t2 is a Leaf: by itself.
  2. t1 a Node: then t2 is a Node too (it holds t1's root pair), by itself. Call RootMinPrio on
     t1 and on t2. Each root pair then has a smaller priority than every other pair of the
     common set, so the two root pairs are equal.                                             W1
  3. The left subtrees then have the same pairs (the pairs whose key is below the root key),
     and so do the right subtrees: by itself, from the key order. Now the induction
     hypotheses: Unique on the two left subtrees, and on the two right subtrees. They are
     yours, since Unique carries {:induction false}. Their requires hold only after both
     RootMinPrio calls, so the calls come after them.                                         W1
  Checkpoints. Without either RootMinPrio call: "a precondition for this call could not be
  proved" at the first subtree call, related location `Pairs(t1) == Pairs(t2)`. Without either
  subtree call (or both): "a postcondition could not be proved on this return path" on
  `ensures t1 == t2`, at the `if t1.Node?` branch. An empty body: the same message, at the
  body's opening brace.
*/

// BEGIN SPEC
lemma {:induction false} Unique(t1: Treap, t2: Treap)
  requires IsTreap(t1) && IsTreap(t2) && Pairs(t1) == Pairs(t2)
  ensures t1 == t2
// END SPEC
{
  if t1.Node? {
    RootMinPrio(t1);
    RootMinPrio(t2);
    // WHY: the induction hypotheses; their requires need both RootMinPrio calls above.
    Unique(t1.left, t2.left);
    Unique(t1.right, t2.right);
  }
}

/* SKELETON · DeleteInsert
  1. Both sides of the ensures are treaps with the same pairs, so one call of Unique, with
     the two sides as its arguments, proves them equal. Its requires follow by themselves: the
     ensures of Insert and Delete give both treaps, and the set algebra (add (k, p), then keep
     the pairs whose key is not k: t has no such pair) is automatic.                          W2
  Checkpoints. With Insert and Delete written, an empty body: "a postcondition could not be
  proved on this return path" on `ensures Delete(Insert(t, k, p), k) == t`, at the body's
  opening brace. (Without {:induction false}, the empty body verifies: Dafny's automatic
  induction proves it. While Insert and Delete are still stubs, it verifies too: see Traps.)
*/

// BEGIN SPEC
lemma {:induction false} DeleteInsert(t: Treap, k: int, p: int)
  requires IsTreap(t) && DistinctPrio(Pairs(t)) && Fresh(t, k, p)
  ensures Delete(Insert(t, k, p), k) == t
// END SPEC
{
  Unique(Delete(Insert(t, k, p), k), t);
}

/* SKELETON · InsertCommutes
  1. W2's shape again: both sides are treaps with the pairs Pairs(t) + {(k1, p1), (k2, p2)},
     by the ensures of Insert, so one call of Unique on the two sides proves them equal. The
     requires of the second Insert on each side (the other pair is still fresh) also follow by
     themselves.                                                                              W2
  Checkpoints. With Insert written, an empty body: "a postcondition could not be proved on
  this return path" on the ensures, at the body's opening brace. (While Insert is still a stub,
  it verifies: see Traps.)
*/

// BEGIN SPEC
lemma InsertCommutes(t: Treap, k1: int, p1: int, k2: int, p2: int)
  requires IsTreap(t) && Fresh(t, k1, p1) && Fresh(t, k2, p2) && k1 != k2 && p1 != p2
  ensures Insert(Insert(t, k1, p1), k2, p2) == Insert(Insert(t, k2, p2), k1, p1)
// END SPEC
{
  Unique(Insert(Insert(t, k1, p1), k2, p2), Insert(Insert(t, k2, p2), k1, p1));
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The priority order compares a node only with its children, so first prove the milestone
    RootMinPrio (R1's shape on both children) and call it where a whole subtree's priorities
    matter: once per node in Insert (R2), on both trees in Unique (W1).
H2. Insert: recursive insert into the side of k, then one rotation if the new subtree's root
    has a smaller priority than the node. Join compares the two roots' priorities (R3); Delete
    is a key descent ending in Join. Unique: induction on t1, the roots are equal because each
    is the least-priority pair of the same set (W1). DeleteInsert and InsertCommutes: one Unique
    call each (W2).
H3. Insert's left case: RootMinPrio(t); match Insert(l, k, p) case Node(a, y, yp, b) =>
      if yp < xp then Node(a, y, yp, Node(b, x, xp, r)) else Node(Node(a, y, yp, b), x, xp, r)
    Join's last case: if ap < bp then Node(al, ak, ap, Join(ar, b)) else Node(Join(a, bl), bk, bp, br)
    Unique: if t1.Node? { RootMinPrio(t1); RootMinPrio(t2); Unique(t1.left, t2.left);
      Unique(t1.right, t2.right); }
    DeleteInsert: Unique(Delete(Insert(t, k, p), k), t);
*/
