// H019 | Binary search tree | 45-90 min | datatype, Contents set, BST invariant, milestones
// GOAL
//   Implement membership, insert and delete on an immutable binary search tree (Contents and
//   Inorder are ghost functions, so Contains cannot just ask them). Each operation keeps the BST
//   property and changes Contents as specified. Then prove that the in-order traversal is strictly
//   increasing.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each spec region below with a hole has a SKELETON: the order in which those entries are used.

/* SKELETON · Contains
  1. `match t`: a Leaf holds nothing; at a Node(l, k, r), compare x with k.                   R1
  2. x < k: the answer is the one for l. BST(t) unfolds one level in this branch: every key of
     r is > k > x, so r cannot hold x, and BST(l) gives the recursive call its `requires`.
     x > k: the same with r. x == k: found. The recursive call's `ensures` is the answer for
     that subtree; nothing else is needed.                                                    R1
  Contents and Inorder are `ghost function`s: they exist only for specifications, so a compiled
  body cannot call them, and Contains computes its answer from the keys in the tree. The spec
  does not fix how many nodes are visited (a search of both subtrees verifies too); skipping the
  subtree that cannot hold x is the BST part (R1).
  Checkpoints. Recursing into the wrong subtree (Contains(r, x) when x < k): one error, "a
  postcondition could not be proved on this return path", on
  `ensures Contains(t, x) <==> x in Contents(t)`. The body `x in Contents(t)`, or
  `InorderContents(t); x in Inorder(t)`: a resolution error, "a call to a ghost function is
  allowed only in specification contexts".
*/

// BEGIN SPEC
datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)

ghost function Contents(t: Tree): set<int>
{
  match t
  case Leaf => {}
  case Node(l, k, r) => Contents(l) + {k} + Contents(r)
}

ghost predicate BST(t: Tree)
{
  match t
  case Leaf => true
  case Node(l, k, r) =>
    BST(l) && BST(r) &&
    (forall x :: x in Contents(l) ==> x < k) &&
    (forall x :: x in Contents(r) ==> x > k)
}

function Contains(t: Tree, x: int): bool
  requires BST(t)
  ensures Contains(t, x) <==> x in Contents(t)
// END SPEC
{
  match t
  case Leaf => false
  case Node(l, k, r) =>
    if x < k then Contains(l, x)
    else if x > k then Contains(r, x)
    else true
}

/* SKELETON · Insert
  1. `match t`: a Leaf becomes a one-node tree holding x.                                     R1
  2. At a Node(l, k, r): insert into the subtree on x's side and rebuild the node around the
     result; x == k: t is unchanged. The rebuilt node is a BST because the recursive call's
     `ensures` say what the new subtree holds (for l: Contents(l) + {x}, all < k).
     Only those `ensures` are known about it.                                                 R2
  Checkpoints. Returning the subtree's result without rebuilding the node (Insert(l, x) in place
  of the rebuilt node): one error, "a postcondition could not be proved on this return path", on
  `ensures Contents(Insert(t, x)) == Contents(t) + {x}`.
*/

// BEGIN SPEC
function Insert(t: Tree, x: int): Tree
  requires BST(t)
  ensures BST(Insert(t, x))
  ensures Contents(Insert(t, x)) == Contents(t) + {x}
// END SPEC
{
  match t
  case Leaf => Node(Leaf, x, Leaf)
  case Node(l, k, r) =>
    if x < k then Node(Insert(l, x), k, r)
    else if x > k then Node(l, k, Insert(r, x))
    else t
}

/* SKELETON · Delete
  1. Leaf: nothing to delete. x < k or x > k: delete on that side and rebuild, as in Insert. R1, R2
  2. x == k and no right subtree: the answer is l.
  3. x == k and a right subtree: take the smallest key m out of r with the milestone RemoveMin,
     a tuple result unpacked as `var (m, r') := RemoveMin(r);`, and put m where k was.       R3
     The new node is a BST only if RemoveMin's `ensures` say enough: m came from r (so it is
     above every key of l), r' is a BST, Contents(r') is Contents(r) without m, and m is below
     every key of r'. W1 is the same shape on a heap.                                    R3, W1
  4. RemoveMin itself recurses down the left side and rebuilds the path on the way back. R2, R3
  Checkpoints. Without RemoveMin's last `ensures` (m below every key left): one error, "a
  postcondition could not be proved on this return path", on `ensures BST(Delete(t, x))`, whose
  related location is the BST clause `(forall x :: x in Contents(r) ==> x > k)`. Without
  `ensures RemoveMin(t).0 in Contents(t)`: two such errors, one on `ensures BST(Delete(t, x))`
  (related location now the clause `(forall x :: x in Contents(l) ==> x < k)`) and one on
  `ensures Contents(Delete(t, x)) == Contents(t) - {x}`.
*/

// BEGIN SPEC
function Delete(t: Tree, x: int): Tree
  requires BST(t)
  ensures BST(Delete(t, x))
  ensures Contents(Delete(t, x)) == Contents(t) - {x}
// END SPEC
{
  match t
  case Leaf => Leaf
  case Node(l, k, r) =>
    if x < k then Node(Delete(l, x), k, r)
    else if x > k then Node(l, k, Delete(r, x))
    else if r == Leaf then l
    else
      var (m, r') := RemoveMin(r);
      Node(l, m, r')
}

// MILESTONE (optional: change or delete)
// Remove the smallest key of a non-empty tree; return it together with the remaining tree.
function RemoveMin(t: Tree): (int, Tree)
  requires BST(t) && t != Leaf
  ensures BST(RemoveMin(t).1)
  ensures RemoveMin(t).0 in Contents(t)
  ensures Contents(RemoveMin(t).1) == Contents(t) - {RemoveMin(t).0}
  ensures forall y :: y in Contents(RemoveMin(t).1) ==> RemoveMin(t).0 < y
{
  match t
  case Node(l, k, r) =>
    if l == Leaf then (k, r)
    else
      var (m, l') := RemoveMin(l);
      (m, Node(l', k, r))
}

/* SKELETON · InorderSorted
  1. `match t`; the Leaf case is empty.                                                       R4
  2. At a Node(l, k, r): the lemma for l and for r (the induction hypotheses), and the milestone
     InorderContents for l and for r, which turns "is in Inorder(l)" into "is in Contents(l)".   R4
  3. Name s := Inorder(t) and n := |Inorder(l)|, then one `forall i, j | 0 <= i < j < |s|
     ensures s[i] < s[j] { … }` statement, split on where i and j fall: both before n (inside
     Inorder(l)); i before n and j at n (the root) or after it; i == n; both after n (inside
     Inorder(r)).                                                                         W2, W3
  4. In each case, write down the middle fact the verifier needs: the membership of s[i] or s[j]
     in Contents(l) or Contents(r), so that BST's bounds fire (R5); and, for two positions inside
     Inorder(r), their shifted indices into Inorder(r), so that the hypothesis for r fires (R6).
  Checkpoints. Without the InorderContents call for l: one error, "assertion might not hold", on
  the assert that s[i] is in Contents(l). Without one of the membership asserts, or without the
  shift assert in the both-in-Inorder(r) case: "possible violation of postcondition of forall
  statement" on the forall statement. Without the two recursive calls of step 2: it still
  verifies (Dafny's automatic induction supplies them for this lemma).
*/

// BEGIN SPEC
ghost function Inorder(t: Tree): seq<int>
{
  match t
  case Leaf => []
  case Node(l, k, r) => Inorder(l) + [k] + Inorder(r)
}

lemma InorderSorted(t: Tree)
  requires BST(t)
  ensures forall i, j :: 0 <= i < j < |Inorder(t)| ==> Inorder(t)[i] < Inorder(t)[j]
// END SPEC
{
  match t
  case Leaf =>
  case Node(l, k, r) =>
    InorderSorted(l);
    InorderSorted(r);
    InorderContents(l);
    InorderContents(r);
    var s := Inorder(t);
    var n := |Inorder(l)|;
    forall i, j | 0 <= i < j < |s| ensures s[i] < s[j] {
      if j < n {
      } else if i < n {
        assert s[i] in Contents(l);
        if j > n { assert s[j] in Contents(r); }
      } else if i == n {
        assert s[j] in Contents(r);
      } else {
        assert s[i] == Inorder(r)[i - n - 1] && s[j] == Inorder(r)[j - n - 1];
      }
    }
}

// MILESTONE (optional: change or delete)
lemma InorderContents(t: Tree)
  ensures forall x :: x in Inorder(t) <==> x in Contents(t)
{
  match t
  case Leaf =>
  case Node(l, _, r) => InorderContents(l); InorderContents(r);
}

// BEGIN SPEC
method Client()
{
  var t := Insert(Insert(Insert(Leaf, 5), 2), 8);
  t := Delete(t, 5);
  assert Contents(t) == {2, 8};
  assert Contains(t, 8) && !Contains(t, 5);
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Contains and Insert follow the BST ordering down one path (R1, R2); Contents and Inorder are
    ghost, so Contains cannot just ask them. Delete is the classic three cases; the hard one is a
    node with two children (R3). InorderSorted is an induction (R4).
H2. Two children: replace k by the minimum m of the right subtree and delete m from there
    (RemoveMin, a tuple result, R3; W1 has the shape). Its `ensures` must say m is smaller than
    everything left in the right subtree, so the new node is still a BST. InorderSorted: the lemma
    and InorderContents on both subtrees, then a forall statement split by position (W3's shape,
    with two indices), with R5 and R6 steps in the cases.
H3. else if r == Leaf then l else var (m, r') := RemoveMin(r); Node(l, m, r')
    RemoveMin: if l == Leaf then (k, r) else var (m, l') := RemoveMin(l); (m, Node(l', k, r))
    InorderSorted, i in Inorder(l): assert s[i] in Contents(l);  j in Inorder(r) (j > n):
    assert s[j] in Contents(r);  both in Inorder(r):
    assert s[i] == Inorder(r)[i - n - 1] && s[j] == Inorder(r)[j - n - 1];
*/
