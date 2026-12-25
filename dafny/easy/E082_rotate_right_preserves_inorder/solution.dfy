// E082 | Rotate right preserves in-order | 1-2 min | datatype, nested pattern, shape requires, ghost abstraction
// GOAL
//   Tree is a binary tree with an int key at every Node. Inorder(t) is its keys in order: the left
//   subtree's, then the node's key, then the right subtree's. Write RotR(t), the right rotation
//   that rebalances search trees: t's left child becomes the root and t becomes its right child,
//   and the in-order sequence does not change. The three subtrees below these two nodes are reused
//   as they are, in the same left-to-right order. The requires says t and its left child are nodes.
//   Inorder is a ghost function: the ensures may use it, the body may not.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · RotR
  1. One match on t with ONE nested case, Node(Node(…), …, …): it names the left child's
     key and two subtrees, and t's own key and right subtree, in one pattern.                R1
  2. No other case: the requires rules out Leaf and a node whose left child is Leaf, so the
     match needs no case for them.                                                          R2
  3. Build the result from the five names. Read off Inorder(t) as five pieces in order; the
     result must list the same five pieces, with the left child's key at the root and t's key
     at the root's right child. Each subtree keeps its place in that order.                 R3, W1
  4. No proof: the verifier unfolds Inorder on both sides and regroups the `+`.             R3
  Checkpoints. The stub (t itself): "a postcondition could not be proved on this return path"
  four times: on the first ensures, twice on the second, and on the last (the subtrees). The two
  keys exchanged (t's key at the root): that error once, on the first ensures. The middle subtree
  and t's right subtree exchanged: that error twice, on the Inorder ensures and on the last one.
*/

// BEGIN SPEC
datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)

ghost function Inorder(t: Tree): seq<int>
{
  match t
  case Leaf => []
  case Node(l, k, r) => Inorder(l) + [k] + Inorder(r)
}

function RotR(t: Tree): Tree
  requires t.Node? && t.left.Node?
  ensures RotR(t).Node? && RotR(t).key == t.left.key
  ensures RotR(t).right.Node? && RotR(t).right.key == t.key
  ensures Inorder(RotR(t)) == Inorder(t)
  // the three other subtrees, left to right, are the old ones
  ensures [RotR(t).left, RotR(t).right.left, RotR(t).right.right] == [t.left.left, t.left.right, t.right]
// END SPEC
{
  match t
  case Node(Node(a, x, b), y, c) => Node(a, x, Node(b, y, c))
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Name the grandchildren with one nested pattern (R1); the requires means that one case is
    enough (R2).
H2. With t = Node(Node(a, x, b), y, c), Inorder(t) is a, x, b, y, c. Keep that order, with x at
    the root and y as its right child (R3; W1 is the same move on a rope, mirrored).
H3. match t  case Node(Node(a, x, b), y, c) => Node(a, x, Node(…, y, …))
*/
