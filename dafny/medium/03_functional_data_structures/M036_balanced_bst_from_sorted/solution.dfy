// M036 | Balanced BST from a sorted sequence | 12-18 min | recursion on slices, ensures at recursive calls, lemma call in a function body, bridge lemmas
// GOAL
//   A Tree is Leaf or Node(left, key, right) with int keys. Inorder(t) lists the keys left to
//   right (the left subtree's list, the key, the right subtree's list), Contents(t) is the set of
//   its keys and Size(t) the number of its nodes. BST(t) says that at every node the left
//   subtree's keys are all below the key and the right subtree's keys all above it.
//   SizeBalanced(t) says that at every node the sizes of the two subtrees differ by at most 1.
//   StrictlySorted(s) says that every element of s is below every later one. Write FromSorted(s),
//   a tree whose in-order list is exactly s, that is a BST, and that is size-balanced.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · FromSorted
  1. The empty sequence: Leaf. Every later step works on a nonempty s.                      R1
  2. Otherwise split at the middle, m := |s| / 2; s is nonempty, so 0 <= m < |s|. The key is
     s[m], the left subtree is built from s[..m] and the right one from s[m + 1..]. Name the two
     recursive results with var, so that the later steps can talk about them. Both slices are
     strictly sorted by themselves.                                                          R1
  3. What is known with no step: FromSorted's own ensures at the two recursive calls, so the
     in-order lists of l and r are s[..m] and s[m + 1..], and both are BSTs and size-balanced
     (R2). The three pieces put back together are s, so the Inorder ensures holds already.  R1, R2
  4. What is missing: BST and SizeBalanced of the new node read Contents(l) and Size(l) (and the
     same for r), and the ensures says nothing about those. Two bridge lemmas, outside the spec
     region, carry the facts over from Inorder: Size(t) is the length of Inorder(t), and x is in
     Contents(t) exactly when x is in Inorder(t). Dafny's automatic induction proves both with
     an empty body.                                                                           R3
  5. Call each bridge lemma on l and on r, before the Node expression. Then the lengths of the
     two slices give the balance (W1's shape), and the sorted slices put every key of l below
     s[m] and every key of r above it (W2's shape).                                  R4, W1, W2
  Checkpoints. Steps 1–3 alone (no lemma calls): four errors, "a postcondition could not be
  proved on this return path", at the Node expression; their related locations are the two
  Contents clauses of BST (`forall x :: x in Contents(l) ==> x < k`, and the one for r) and the
  two comparisons of SizeBalanced's `-1 <= Size(l) - Size(r) <= 1`. Without the Contents bridge
  on l only: one of those errors, the one at `x in Contents(l)`. Without the Size bridge on l
  or on r: the two errors at `-1 <= Size(l) - Size(r) <= 1`. A bridge lemma marked
  {:induction false} with an empty body: the same message on the lemma's own ensures, at the
  body's opening brace.
*/

// BEGIN SPEC
datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)

ghost function Inorder(t: Tree): seq<int>
{
  match t
  case Leaf => []
  case Node(l, k, r) => Inorder(l) + [k] + Inorder(r)
}

ghost function Contents(t: Tree): set<int>
{
  match t
  case Leaf => {}
  case Node(l, k, r) => Contents(l) + {k} + Contents(r)
}

ghost function Size(t: Tree): nat
{
  match t
  case Leaf => 0
  case Node(l, _, r) => Size(l) + 1 + Size(r)
}

ghost predicate BST(t: Tree)
{
  match t
  case Leaf => true
  case Node(l, k, r) =>
    BST(l) && BST(r)
    && (forall x :: x in Contents(l) ==> x < k)
    && (forall x :: x in Contents(r) ==> k < x)
}

ghost predicate SizeBalanced(t: Tree)
{
  match t
  case Leaf => true
  case Node(l, _, r) =>
    SizeBalanced(l) && SizeBalanced(r) && -1 <= Size(l) - Size(r) <= 1
}

ghost predicate StrictlySorted(s: seq<int>)
{
  forall i, j :: 0 <= i < j < |s| ==> s[i] < s[j]
}

function FromSorted(s: seq<int>): Tree
  requires StrictlySorted(s)
  ensures Inorder(FromSorted(s)) == s
  ensures BST(FromSorted(s)) && SizeBalanced(FromSorted(s))
  decreases |s|
// END SPEC
{
  if |s| == 0 then Leaf
  else
    var m := |s| / 2;
    var l := FromSorted(s[..m]);
    var r := FromSorted(s[m + 1..]);
    // WHY: the ensures gives Inorder of l and r, but BST and SizeBalanced read Size and Contents.
    SizeInorder(l);
    SizeInorder(r);
    ContentsInorder(l);
    ContentsInorder(r);
    Node(l, s[m], r)
}

// WHY: Dafny's automatic induction proves both bridges (one call per subtree, made for you).
lemma SizeInorder(t: Tree)
  ensures Size(t) == |Inorder(t)|
{
}

lemma ContentsInorder(t: Tree)
  ensures forall x :: x in Contents(t) <==> x in Inorder(t)
{
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. At the recursive calls FromSorted's own ensures is known (R2): Inorder, BST and SizeBalanced
    of l and r. The errors' related locations show what is missing: Contents and Size of l and r,
    which BST and SizeBalanced of the new node read.
H2. Split at m := |s| / 2 with key s[m] (R1). Two bridge lemmas from Inorder to Size and to
    Contents (R3), each called on l and on r before the Node expression (R4; W1 and W2 are the
    two halves of the job on ropes).
H3. lemma SizeInorder(t: Tree) ensures Size(t) == |Inorder(t)| { }
    lemma ContentsInorder(t: Tree) ensures forall x :: x in Contents(t) <==> x in Inorder(t) { }
    In the body, after var l := FromSorted(s[..m]); var r := FromSorted(s[m + 1..]);
    write SizeInorder(l); SizeInorder(r); ContentsInorder(l); ContentsInorder(r); then the Node.
*/
