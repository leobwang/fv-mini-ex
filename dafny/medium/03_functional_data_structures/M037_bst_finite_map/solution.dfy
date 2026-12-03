// M037 | BST as a finite map | 10-15 min | map-valued abstraction, map union and update, lemma call in a function body, Option result
// GOAL
//   A Tree stores a value at each key: Node(left, key, val, right). Keys(t) is the set of its keys,
//   and BST(t) says that at every node the keys of the left subtree are < key and those of the right
//   subtree are > key (no key occurs twice). Model(t) is the tree read as a finite map from key to
//   value: a node's map is the union of its subtrees' maps, Model(l) + Model(r) (on a key in both,
//   the right map's value wins), updated with key := val. Option<T> is None or Some(value). Write
//   Lookup(t, k), which returns Some of k's value in Model(t), or None when k is not a key; and
//   Insert(t, k, v), which keeps BST and gives Model(t) with k mapped to v (an existing value is
//   overwritten). Keys and Model are ghost functions: a function's returned expression may not
//   use them (asserts and lemma calls in its body may), so Lookup searches the tree.
//
// GUIDE
//   Entries R1–R3 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Lookup
  1. A link lemma first, outside the spec regions: the keys of the map are the keys of the tree,
     Model(t).Keys == Keys(t). BST speaks of Keys and the ensures of Model; this lemma is the
     bridge. Dafny proves it by automatic induction, so its body can stay empty.               R2
  2. `match t`: a Leaf has no keys, so None. At Node(l, x, w, r), compare k with x:
     k < x: Lookup(l, k); k > x: Lookup(r, k); k == x: Some(w). Model(t) unfolds by itself
     to (Model(l) + Model(r))[x := w], and the recursive call's ensures is known.              R1
  3. In the Node case, before comparing, call the link lemma on l and on r (`L(l); L(r); …`).
     k < x: the answer is read from Model(l) through the union, which needs k !in Model(r)
     (the right map wins). BST(t) gives every key of r > x, but as Keys(r); the lemma on r
     turns that into Model(r). k > x: a miss in r must also be a miss in the whole map, so k
     must not be a key of Model(l): the lemma on l. W1 is this shape.                  R1, R2, W1
  Checkpoints. Without the call on r: one error, "a postcondition could not be proved on this
  return path", on Lookup's ensures, pointing at the call Lookup(l, k). Without the call on l:
  the same error, pointing at Lookup(r, k). The link lemma with {:induction false} and an
  empty body: the same error on the lemma's ensures, at the body's opening brace (it then needs
  a `match` and its own calls on l and r). The body `if k in Model(t) then … else None`:
  rejected before verification, "a call to a ghost function is allowed only in specification
  contexts".
*/

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

datatype Tree = Leaf | Node(left: Tree, key: int, val: int, right: Tree)

ghost function Keys(t: Tree): set<int>
{
  match t
  case Leaf => {}
  case Node(l, k, _, r) => Keys(l) + {k} + Keys(r)
}

ghost predicate BST(t: Tree)
{
  match t
  case Leaf => true
  case Node(l, k, _, r) =>
    BST(l) && BST(r) &&
    (forall y :: y in Keys(l) ==> y < k) &&
    (forall y :: y in Keys(r) ==> y > k)
}

ghost function Model(t: Tree): map<int, int>
{
  match t
  case Leaf => map[]
  case Node(l, k, v, r) => (Model(l) + Model(r))[k := v]
}

function Lookup(t: Tree, k: int): Option<int>
  requires BST(t)
  ensures Lookup(t, k) == if k in Model(t) then Some(Model(t)[k]) else None
// END SPEC
{
  match t
  case Leaf => None
  case Node(l, x, w, r) =>
    // WHY: BST speaks of Keys, the ensures of Model; the lemma links them on both subtrees.
    ModelKeys(l);
    ModelKeys(r);
    if k < x then Lookup(l, k)
    else if k > x then Lookup(r, k)
    else Some(w)
}

lemma ModelKeys(t: Tree)
  ensures Model(t).Keys == Keys(t)
{
}

/* SKELETON · Insert
  1. `match t`: a Leaf becomes the one-node tree Node(Leaf, k, v, Leaf).
  2. At Node(l, x, w, r) with k == x: the same node with v for w, Node(l, k, v, r). The two
     maps are equal key by key with no step of yours.                                          R3
  3. k < x: insert into l and rebuild the node around the result. Name it,
     `var l' := Insert(l, k, v);`, so the lemma call and the node share one term (calling
     the lemma on Insert(l, k, v) itself works too). Two facts to supply:
       BST at the new node: the recursive call gives Model(l') == Model(l)[k := v]; the link
       lemma on l' and on l turns that into the keys of l' (W2's shape: one call on the new
       value, one on the old).                                                             R2, W2
       Model: (Model(l') + Model(r))[x := w] must equal Model(t)[k := v]. Updating the LEFT
       map of a union is updating the union only when k !in Model(r): the lemma on r.      R1, R3
  4. k > x: the mirror image, `var r' := Insert(r, k, v);` and the lemma on r' and on r. No
     call on l is needed here: updating the RIGHT map of a union always is updating the
     union (R3's first probe).                                                             R3, W2
  Checkpoints. In step 3, without the call on l' or without the call on l: one error, "a
  postcondition could not be proved on this return path", on `ensures BST(Insert(t, k, v))`,
  related location `(forall y :: y in Keys(l) ==> y < k)`, pointing at the rebuilt node.
  Without the call on r: the same error on `ensures Model(Insert(t, k, v)) == Model(t)[k := v]`.
  In step 4, without the call on r' or on r: the BST error, related location
  `(forall y :: y in Keys(r) ==> y > k)`.
*/

// BEGIN SPEC
function Insert(t: Tree, k: int, v: int): Tree
  requires BST(t)
  ensures BST(Insert(t, k, v))
  ensures Model(Insert(t, k, v)) == Model(t)[k := v]
// END SPEC
{
  match t
  case Leaf => Node(Leaf, k, v, Leaf)
  case Node(l, x, w, r) =>
    if k < x then
      var l' := Insert(l, k, v);
      ModelKeys(l');
      ModelKeys(l);
      // WHY: updating the LEFT map of a union needs k !in Model(r), or r's value would win.
      ModelKeys(r);
      Node(l', x, w, r)
    else if k > x then
      var r' := Insert(r, k, v);
      ModelKeys(r');
      ModelKeys(r);
      Node(l, x, w, r')
    else
      Node(l, k, v, r)
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Model is ghost, so the bodies walk the tree the way a BST search does; the proof is in the
    facts. Model(t) is a union in which the right map wins (R1), and BST speaks of Keys, not of
    Model: write a lemma linking the two and call it inside the bodies (R2).
H2. Lookup: at a Node, the link lemma on l and on r, then the three-way comparison (W1's shape).
    Insert, branch k < x: the lemma on the new subtree, on l and on r (W2 for BST, R3 for Model);
    branch k > x: on the new subtree and on r.
H3. lemma ModelKeys(t: Tree)
      ensures Model(t).Keys == Keys(t)
    { }
    Insert's branch k < x:
      var l' := Insert(l, k, v); ModelKeys(l'); ModelKeys(l); ModelKeys(r); Node(l', x, w, r)
*/
