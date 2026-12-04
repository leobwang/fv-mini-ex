// M078 | BST rotation preserves order | 15-20 min | Box tree by value, nested match, unreached, assert forall, trigger, Set union, Seq concat
// GOAL
//   A binary search tree of u64 keys: Leaf is empty, Node { left, key, right } holds key with the
//   subtrees left and right (each in a Box). keys() is the set of its keys, inorder() the keys
//   read from left to right, and bst() says that at every node all keys of left are smaller than
//   key and all keys of right larger. Writing (l k r) for a Node, a right rotation turns
//   ((a x b) y c) into (a x (b y c)): the left child's key x becomes the root, the old root y its
//   right child, and the subtree b moves across. rotate_left is the mirror, (a x (b y c)) into
//   ((a x b) y c). Both take the tree by value and return the new one. Prove that the result has
//   that shape, with a, b and c carried over unchanged, and is still a bst with the same inorder
//   sequence and the same key set.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
enum Tree {
    Leaf,
    Node { left: Box<Tree>, key: u64, right: Box<Tree> },
}

impl Tree {
    spec fn keys(self) -> Set<u64>
        decreases self,
    {
        match self {
            Tree::Leaf => Set::empty(),
            Tree::Node { left, key, right } => left.keys().union(right.keys()).insert(key),
        }
    }

    spec fn inorder(self) -> Seq<u64>
        decreases self,
    {
        match self {
            Tree::Leaf => seq![],
            Tree::Node { left, key, right } => left.inorder() + seq![key] + right.inorder(),
        }
    }

    spec fn bst(self) -> bool
        decreases self,
    {
        match self {
            Tree::Leaf => true,
            Tree::Node { left, key, right } => {
                &&& left.bst()
                &&& right.bst()
                &&& forall|k: u64| #[trigger] left.keys().contains(k) ==> k < key
                &&& forall|k: u64| #[trigger] right.keys().contains(k) ==> k > key
            },
        }
    }
}
// END SPEC

impl Tree {
    /* SKELETON · rotate_right
      Name the parts as in the GOAL: self is ((a x b) y c), the result (a x (b y c)).
      1. `match self` by value, binding y and c; in its Node arm `match *left`, binding a, x and b.
         Both Leaf arms are ruled out by the `requires`: unreached(). In spec code
         `*self->left` is still the old left child (a x b), although `match` moved it.        R1
      2. The old left child's own facts (a and b are bsts, b's keys are above x): its bst() is
         folded until a line mentions it.                                                     R2
      3. x < y: x is a key of the old left child, and bst()'s bound on the left subtree fires
         only once a line says so.                                                            R3
      4. Every key of b is below y: an assert forall whose body puts k into the keys of the
         old left child, where the bound is known.                                            R4
      5. Build nr = (b y c) with a `let`. Every key of nr is above x: an assert forall whose body
         splits k by the part of nr it comes from. One of the three parts needs step 3.     R5
      6. nr.bst(): the goal r.bst() unfolds one level and leaves nr.bst() folded, so assert it
         before returning.                                                                    R2
      7. The inorder: unfold inorder() one more level on each of the two subtrees that have
         one (the old left child, nr). The regrouping of the `+` is automatic.                R6
      8. Return the Node (a x nr). The key-set postcondition and the seven shape clauses (the
         two keys, a, b and c unchanged) hold by themselves.
      Checkpoints (measured on the solution). Without step 2: "assertion failed" on `k > x` in
      step 5's assert forall, and on `assert(nr.bst())`. Without the case split in step 5:
      "assertion failed" on that `k > x`. Without step 6: "postcondition not satisfied" on
      `r.bst()`, with ✘ `right.bst()` in the tree. Without either unfold of step 7:
      "postcondition not satisfied" on `r.inorder() == self.inorder()`.
    */
    // BEGIN SPEC
    fn rotate_right(self) -> (r: Tree)
        requires
            self.bst(),
            self is Node,
            (*self->left) is Node,
        ensures
            r is Node,
            (*r->right) is Node,
            r->key == self->left->key,
            r->right->key == self->key,
            *r->left == *self->left->left,
            *r->right->left == *self->left->right,
            *r->right->right == *self->right,
            r.bst(),
            r.inorder() == self.inorder(),
            r.keys() == self.keys(),
    // END SPEC
    {
        match self {
            Tree::Node { left, key: y, right: c } => {
                match *left {
                    Tree::Node { left: a, key: x, right: b } => {
                        // WHY: self.bst() unfolds one level; the old left child's bst() stays folded.
                        assert((*self->left).bst());
                        // WHY: fires bst()'s bound on the left subtree at x, giving x < y.
                        assert((*self->left).keys().contains(x));
                        assert forall|k: u64| #[trigger] b.keys().contains(k) implies k < y by {
                            assert((*self->left).keys().contains(k));
                        }
                        let nr = Tree::Node { left: b, key: y, right: c };
                        assert forall|k: u64| #[trigger] nr.keys().contains(k) implies k > x by {
                            // WHY: the verifier does not split membership of the union by itself.
                            assert(b.keys().contains(k) || c.keys().contains(k) || k == y);
                        }
                        assert(nr.bst());
                        assert((*self->left).inorder() == a.inorder() + seq![x] + b.inorder());
                        assert(nr.inorder() == b.inorder() + seq![y] + c.inorder());
                        Tree::Node { left: a, key: x, right: Box::new(nr) }
                    },
                    Tree::Leaf => unreached(),
                }
            },
            Tree::Leaf => unreached(),
        }
    }

    /* SKELETON · rotate_left
      The mirror: self is (a x (b y c)), the result ((a x b) y c). Steps 1–8 of rotate_right
      with left and right exchanged and every bound turned around: `match *right`, the old right
      child (b y c) is `*self->right`, b's keys must be above x, and the new left child
      nl = (a x b) must have every key below y.                                     R1–R6
      Checkpoints (measured on the solution). Without the case split for nl: "assertion failed"
      on `k < y` in its assert forall. Without `assert(nl.bst())`: "postcondition not
      satisfied" on `r.bst()`.
    */
    // BEGIN SPEC
    fn rotate_left(self) -> (r: Tree)
        requires
            self.bst(),
            self is Node,
            (*self->right) is Node,
        ensures
            r is Node,
            (*r->left) is Node,
            r->key == self->right->key,
            r->left->key == self->key,
            *r->left->left == *self->left,
            *r->left->right == *self->right->left,
            *r->right == *self->right->right,
            r.bst(),
            r.inorder() == self.inorder(),
            r.keys() == self.keys(),
    // END SPEC
    {
        match self {
            Tree::Node { left: a, key: x, right } => {
                match *right {
                    Tree::Node { left: b, key: y, right: c } => {
                        assert((*self->right).bst());
                        assert((*self->right).keys().contains(y));
                        assert forall|k: u64| #[trigger] b.keys().contains(k) implies k > x by {
                            assert((*self->right).keys().contains(k));
                        }
                        let nl = Tree::Node { left: a, key: x, right: b };
                        assert forall|k: u64| #[trigger] nl.keys().contains(k) implies k < y by {
                            assert(a.keys().contains(k) || b.keys().contains(k) || k == x);
                        }
                        assert(nl.bst());
                        assert((*self->right).inorder() == b.inorder() + seq![y] + c.inorder());
                        assert(nl.inorder() == a.inorder() + seq![x] + b.inorder());
                        Tree::Node { left: Box::new(nl), key: y, right: c }
                    },
                    Tree::Leaf => unreached(),
                }
            },
            Tree::Leaf => unreached(),
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Take the tree apart with two nested matches (R1) and rebuild it as (a x (b y c)). The proof
    is about the new right child nr = (b y c): every key of it must be above x, and it must be a
    bst. Both need facts that sit one level down in the old left child, which the verifier does
    not unfold by itself (R2).
H2. In order: unfold the old left child's bst (R2); say that x is one of its keys (R3, gives
    x < y); show b's keys are below y through the old left child's keys (R4); show nr's keys are
    above x by a three-way case split (R5: b's keys by step 2, c's keys by x < y, and y itself);
    assert nr.bst() (R2 on a goal); unfold inorder() on the old left child and on nr (R6).
    rotate_left: the same with left/right and </> exchanged.
H3. rotate_right, in the inner Node arm:
      assert((*self->left).bst());
      assert((*self->left).keys().contains(x));
      assert forall|k: u64| #[trigger] b.keys().contains(k) implies k < y by {
          assert((*self->left).keys().contains(k));
      }
      let nr = Tree::Node { left: b, key: y, right: c };
      assert forall|k: u64| #[trigger] nr.keys().contains(k) implies k > x by {
          assert(b.keys().contains(k) || c.keys().contains(k) || k == y);
      }
    then assert(nr.bst()) and the two inorder unfolds (R6's shape).
*/
