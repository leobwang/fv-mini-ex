// E084 | Local heap order gives a global minimum | 2-3 min | structural induction, multiset membership, heap order
// GOAL
//   Tree is a binary tree of int keys. Elems(t) is the multiset of its keys (a key that occurs
//   twice counts twice). LocalHeap(t) says that at every node the key is <= the key of each
//   non-empty child. Prove that this local order makes the root's key <= every key in the tree.
//   RootIsMin carries {:induction false}, which stops Dafny from proving it by an induction of its
//   own (the empty body would already pass), so you write the induction yourself.
//
// GUIDE
//   Entries R1–R2 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · RootIsMin
  1. `match t` with one case, Node(l, k, r): t.Node? is required, so the Leaf case can be left
     out (or left empty).                                                                       R2
  2. x is in Elems(t) = Elems(l) + {k} + Elems(r), so x is in l, or x == k, or x is in r.       R1
     Split on it: `if x in Elems(l) { … } else if x in Elems(r) { … }`. The case x == k needs
     nothing (k <= k).                                                                          R1, R2
  3. In the branch for l: the induction hypothesis, a call of this lemma on l. Its requires hold
     there: x in Elems(l) already makes l a Node. It gives l.key <= x, and LocalHeap(t) gives
     k <= l.key. The branch for r is the same.                                                  R2, W1
  Checkpoints. Without one of the two calls: one error, "a postcondition could not be proved on
  this return path", with the ensures as related location. The calls without the `if` around
  them: "a precondition for this call could not be proved", at each call. A plain `else` instead
  of `else if x in Elems(r)`: the same precondition error, at the call on r. The call on t
  instead of l: "cannot prove termination; try supplying a decreases clause".
*/

// BEGIN SPEC
datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)

ghost function Elems(t: Tree): multiset<int>
{
  match t
  case Leaf => multiset{}
  case Node(l, k, r) => Elems(l) + multiset{k} + Elems(r)
}

ghost predicate LocalHeap(t: Tree)
{
  match t
  case Leaf => true
  case Node(l, k, r) =>
    (l.Node? ==> k <= l.key) && (r.Node? ==> k <= r.key) && LocalHeap(l) && LocalHeap(r)
}

lemma {:induction false} RootIsMin(t: Tree, x: int)
  requires LocalHeap(t) && t.Node? && x in Elems(t)
  ensures t.key <= x
// END SPEC
{
  match t
  case Node(l, k, r) =>
    if x in Elems(l) {
      RootIsMin(l, x);
    } else if x in Elems(r) {
      RootIsMin(r, x);
    }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Induct on t (R2). In the Node case, ask which part holds x: Elems(t) splits into l, k, r (R1).
H2. For x in l, call the lemma on l: it gives l.key <= x, and the local order gives k <= l.key,
    as W1 chains h <= t.hd <= x. The same for r. Guard each call by its membership test, so its
    requires holds.
H3. match t
    case Node(l, k, r) =>
      if x in Elems(l) { RootIsMin(l, x); } else if x in Elems(r) { RootIsMin(r, x); }
*/
