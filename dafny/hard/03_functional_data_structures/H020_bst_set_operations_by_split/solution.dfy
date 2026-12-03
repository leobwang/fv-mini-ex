// H020 | Join-based set operations on BSTs | 60-120 min | tuple results, set comprehension, recursive bound predicates, lemma calls in function bodies, divide and conquer on two trees, milestones
// GOAL
//   A Tree is Leaf or Node(left, key, right), and Contents(t) is the set of its keys.
//   AllLess(t, b) says every key of t is < b, and AllGreater(t, b) every key is > b; both are
//   defined by recursion on t, not as a quantifier over Contents(t). BST(t) says that at every
//   node the left subtree is AllLess and the right subtree AllGreater than the node's key (so
//   no key appears twice). Implement Union, Intersection and Difference of two BSTs: each
//   result is a BST whose Contents is Contents(t1) + Contents(t2) (union), Contents(t1) *
//   Contents(t2) (intersection) or Contents(t1) - Contents(t2) (difference). The suggested way
//   is divide and conquer: recurse on t1, and split t2 at t1's root key (milestone Split); when
//   the root key must go, glue the two halves with Join2, which needs no middle key. Contents,
//   AllLess, AllGreater and BST are ghost, so the code computes with the keys themselves. The
//   trees are not balanced, and any correct algorithm passes.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each spec region below with a hole has a SKELETON: the order in which those entries are used.

/* SKELETON · Union
  1. The milestone Bounds first. BST is built from AllLess and AllGreater, which recurse on the
     tree, and the verifier never turns AllLess(t, b) into "every key in Contents(t) is < b" by
     itself, nor back. Bounds states the four directions. Induction on t: Bounds on l and on r,
     and one assert that names the root key as a member of Contents(t). Automatic induction
     proves the two directions into AllLess and AllGreater with no call (they need only the
     assert); the two calls are for the directions out of them.                             R1
  2. The milestone Split(t, k), a three-part result: the keys below k (a BST), whether k is a
     key, the keys above k (a BST). Recurse into the side of t's root key x that k falls on,
     and rebuild the node around the part that comes back: for k < x, Split(l, k) = (a, f, b)
     gives (a, f, Node(b, x, r)). Call Bounds on l and r (their keys are below and above x)
     and on the part that goes under x (b, or a for k > x).                             R2, R3
  3. Union: a Leaf t1 gives t2. At Node(l, k, r): `var (a, _, b) := Split(t2, k);`, then
     Union(l, a) and Union(r, b). No decreases clause: t1, the first parameter, shrinks.   R3, R4
  4. Build Node(L, k, R) from the two results. BST(t1) unfolds one level by itself at
     Node(l, k, r), and so do Contents and BST of the node you build; the Contents ensures
     then needs no step. Its BST needs AllLess(L, k) and AllGreater(R, k), and the verifier
     knows only Contents(L) == Contents(l) + Contents(a) (and the same for R). Call Bounds on
     l and r (out of BST(t1): their keys are below and above k) and on L and R (back in), as
     in W1.                                                                             R2, W1
  Checkpoints. In Bounds, without the call on l (or on r): "a postcondition could not be
  proved on this return path" at `case Node(l, k, r) =>`, on its first ensures (the third
  fails too, but Dafny reports only the first there). Without the assert on the root key: the
  same error three times, on its second ensures, one per conjunct of AllLess. A Bounds with an
  empty body: the same error at the body's opening brace, on the second and fourth ensures;
  Dafny stops at five errors by default (`--error-limit`), and with a higher limit a sixth
  shows, on the first ensures. In Union, without the call on L: the same error twice at `Node(L, k, R)`, on
  `ensures BST(Union(t1, t2))`, with related location the `AllLess(l, k)` of BST and then a
  conjunct of AllLess. Without the call on l: the same two errors. In Split, without the call
  on the part that goes under x: two such errors, on
  `ensures BST(Split(t, k).0) && BST(Split(t, k).2)`.
*/

// BEGIN SPEC
datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)

ghost function Contents(t: Tree): set<int>
{
  match t
  case Leaf => {}
  case Node(l, k, r) => Contents(l) + {k} + Contents(r)
}

ghost predicate AllLess(t: Tree, b: int)
{
  match t
  case Leaf => true
  case Node(l, k, r) => AllLess(l, b) && k < b && AllLess(r, b)
}

ghost predicate AllGreater(t: Tree, b: int)
{
  match t
  case Leaf => true
  case Node(l, k, r) => AllGreater(l, b) && k > b && AllGreater(r, b)
}

ghost predicate BST(t: Tree)
{
  match t
  case Leaf => true
  case Node(l, k, r) => BST(l) && BST(r) && AllLess(l, k) && AllGreater(r, k)
}

function Union(t1: Tree, t2: Tree): Tree
  requires BST(t1) && BST(t2)
  ensures BST(Union(t1, t2))
  ensures Contents(Union(t1, t2)) == Contents(t1) + Contents(t2)
// END SPEC
{
  match t1
  case Leaf => t2
  case Node(l, k, r) =>
    var (a, _, b) := Split(t2, k);
    var L := Union(l, a);
    var R := Union(r, b);
    // WHY: AllLess and AllGreater are recursions; Bounds turns them into facts about Contents and back.
    Bounds(l, k); Bounds(r, k); Bounds(L, k); Bounds(R, k);
    Node(L, k, R)
}

// MILESTONE (optional: change or delete)
// AllLess and AllGreater, each as a quantifier over Contents(t), in both directions.
lemma Bounds(t: Tree, b: int)
  ensures AllLess(t, b) ==> forall x :: x in Contents(t) ==> x < b
  ensures (forall x :: x in Contents(t) ==> x < b) ==> AllLess(t, b)
  ensures AllGreater(t, b) ==> forall x :: x in Contents(t) ==> x > b
  ensures (forall x :: x in Contents(t) ==> x > b) ==> AllGreater(t, b)
{
  match t
  case Leaf =>
  case Node(l, k, r) =>
    Bounds(l, b);
    Bounds(r, b);
    // WHY: the quantifier gives k < b only at a term `k in Contents(t)`; this assert writes it down.
    assert k in Contents(t);
}

// MILESTONE (optional: change or delete)
// Split t at k: the keys below k, whether k is a key, and the keys above k.
function Split(t: Tree, k: int): (Tree, bool, Tree)
  requires BST(t)
  ensures BST(Split(t, k).0) && BST(Split(t, k).2)
  ensures Split(t, k).1 <==> k in Contents(t)
  ensures Contents(Split(t, k).0) == set x | x in Contents(t) && x < k
  ensures Contents(Split(t, k).2) == set x | x in Contents(t) && x > k
{
  match t
  case Leaf => (Leaf, false, Leaf)
  case Node(l, x, r) =>
    Bounds(l, x); Bounds(r, x);
    if k < x then
      var (a, f, b) := Split(l, k);
      Bounds(b, x);
      (a, f, Node(b, x, r))
    else if k > x then
      var (a, f, b) := Split(r, k);
      Bounds(a, x);
      (Node(l, x, a), f, b)
    else (l, true, r)
}

/* SKELETON · Intersection
  1. As in Union: split t2 at k, then Intersection(l, a) and Intersection(r, b).          R3, R4
  2. Then the flag f says whether k is in t2. If it is, k stays: Node(L, k, R), with the same
     four Bounds calls as in Union. If not, k must go, and the milestone Join2 glues L and R
     with no middle key.                                                                 R2, W1
  3. Join2(L, R) requires every key of L below every key of R, a quantifier over pairs. It
     holds through k: the keys of L are < k and those of R are > k, which the Bounds calls on
     L and R state.                                                                          R2
  4. The milestone Join2(a, b) itself: walk down the right side of a, Node(l, k, Join2(r, b)).
     The recursive call's pair requires and the new right subtree's AllGreater both need
     "every key of b is > k". That is the pair requires at the pair (k, y), and the verifier
     tries that pair only once the term `k in Contents(a)` is written down: assert it (R5).
     Then Bounds on r (out) and on Join2(r, b) (in).                                 R5, R2, W2
  Checkpoints. In Join2, without the assert `k in Contents(a)`: "function precondition could
  not be proved" at the recursive call `Join2(r, b)` (related location: the pair requires),
  and three times "a postcondition could not be proved on this return path" at
  `Node(l, k, j)`, on `ensures BST(Join2(a, b))`. Without the Bounds call on Join2(r, b): the
  latter error twice. In Intersection, without the call on L: the same error twice at
  `Node(L, k, R)`, on `ensures BST(Intersection(t1, t2))`. Without the call on l: one such
  error at `Join2(L, R)`, on the Contents ensures (a key of l that is in t2 is then not known
  to be below k, so not known to be in a).
*/

// BEGIN SPEC
function Intersection(t1: Tree, t2: Tree): Tree
  requires BST(t1) && BST(t2)
  ensures BST(Intersection(t1, t2))
  ensures Contents(Intersection(t1, t2)) == Contents(t1) * Contents(t2)
// END SPEC
{
  match t1
  case Leaf => Leaf
  case Node(l, k, r) =>
    var (a, f, b) := Split(t2, k);
    var L := Intersection(l, a);
    var R := Intersection(r, b);
    Bounds(l, k); Bounds(r, k); Bounds(L, k); Bounds(R, k);
    if f then Node(L, k, R) else Join2(L, R)
}

// MILESTONE (optional: change or delete)
// Glue two BSTs whose keys are all in order, with no key in between.
function Join2(a: Tree, b: Tree): Tree
  requires BST(a) && BST(b)
  requires forall x, y :: x in Contents(a) && y in Contents(b) ==> x < y
  ensures BST(Join2(a, b))
  ensures Contents(Join2(a, b)) == Contents(a) + Contents(b)
{
  match a
  case Leaf => b
  case Node(l, k, r) =>
    // WHY: the pair requires fires at (k, y) only once the term `k in Contents(a)` is there.
    assert k in Contents(a);
    Bounds(r, k);
    var j := Join2(r, b);
    Bounds(j, k);
    Node(l, k, j)
}

/* SKELETON · Difference
  1. The mirror image of Intersection: split t2 at k and recurse on (l, a) and (r, b). If k is
     in t2 it must go (Join2); if not, it stays (Node).                                   R3, R4
  2. The same four Bounds calls, before the `if`.                                         R2, W1
  Checkpoints. Without the call on r: "function precondition could not be proved" at
  `Join2(L, R)` (related location: Join2's pair requires), "a postcondition could not be
  proved on this return path" at the same place on the Contents ensures, and the latter
  three more times at `Node(L, k, R)`, on `ensures BST(Difference(t1, t2))` (related
  location: the `AllGreater(r, k)` of BST, then a conjunct of AllGreater). Without the call
  on L: the latter twice at `Node(L, k, R)`.
*/

// BEGIN SPEC
function Difference(t1: Tree, t2: Tree): Tree
  requires BST(t1) && BST(t2)
  ensures BST(Difference(t1, t2))
  ensures Contents(Difference(t1, t2)) == Contents(t1) - Contents(t2)
// END SPEC
{
  match t1
  case Leaf => Leaf
  case Node(l, k, r) =>
    var (a, f, b) := Split(t2, k);
    var L := Difference(l, a);
    var R := Difference(r, b);
    Bounds(l, k); Bounds(r, k); Bounds(L, k); Bounds(R, k);
    if f then Join2(L, R) else Node(L, k, R)
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every operation recurses on t1 and splits t2 at t1's root key (Split, a three-part result,
    R3). When the root key must go, Join2 glues the halves. The proofs are about AllLess and
    AllGreater: the verifier does not connect them to Contents, so prove the Bounds milestone
    (R1) and call it inside the function bodies (R2).
H2. Bounds: induction on t, plus an assert that the root key is in Contents(t) (R1). In each
    operation, call Bounds on the two subtrees of t1 (to get their keys below/above k out of
    BST(t1)) and on the two recursive results (to put AllLess/AllGreater back in), as in W1.
    Join2 walks down the right side of a; it needs the pivot assert of R5 (W2's shape).
H3. Bounds: match t case Leaf => case Node(l, k, r) => Bounds(l, b); Bounds(r, b);
      assert k in Contents(t);
    Union at Node(l, k, r): var (a, _, b) := Split(t2, k); var L := Union(l, a);
      var R := Union(r, b); Bounds(l, k); Bounds(r, k); Bounds(L, k); Bounds(R, k); Node(L, k, R)
    Join2 at Node(l, k, r): assert k in Contents(a); Bounds(r, k); var j := Join2(r, b);
      Bounds(j, k); Node(l, k, j)
*/
