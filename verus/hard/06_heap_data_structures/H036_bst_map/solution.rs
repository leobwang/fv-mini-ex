// H036 | BST map | 1-2 h | Box, enum, Map view, union_prefer_right, decreases self, =~=
// GOAL
//   A binary search tree of u64 keys/values, viewed as a Map. Implement lookup, insert and delete
//   (by value: they consume the tree and return the new one) so the view behaves like a Map
//   and the BST ordering invariant `bst()` is preserved.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The three functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
enum Tree {
    Leaf,
    Node { left: Box<Tree>, key: u64, val: u64, right: Box<Tree> },
}

impl Tree {
    spec fn as_map(self) -> Map<u64, u64>
        decreases self,
    {
        match self {
            Tree::Leaf => Map::empty(),
            Tree::Node { left, key, val, right } =>
                left.as_map().union_prefer_right(right.as_map()).insert(key, val),
        }
    }

    spec fn bst(self) -> bool
        decreases self,
    {
        match self {
            Tree::Leaf => true,
            Tree::Node { left, key, val, right } => {
                &&& left.bst()
                &&& right.bst()
                &&& forall|k: u64| #[trigger] left.as_map().dom().contains(k) ==> k < key
                &&& forall|k: u64| #[trigger] right.as_map().dom().contains(k) ==> k > key
            },
        }
    }
}
// END SPEC

// MILESTONE (optional: change or delete)
proof fn lemma_go_left(t: Tree, k: u64)
    requires t.bst(), t is Node, k < t->key,
    ensures
        t.as_map().dom().contains(k) == t->left.as_map().dom().contains(k),
        t.as_map().dom().contains(k) ==> t.as_map()[k] == t->left.as_map()[k],
{
    assert(!t->right.as_map().dom().contains(k));
}

// MILESTONE (optional: change or delete)
proof fn lemma_go_right(t: Tree, k: u64)
    requires t.bst(), t is Node, k > t->key,
    ensures
        t.as_map().dom().contains(k) == t->right.as_map().dom().contains(k),
        t.as_map().dom().contains(k) ==> t.as_map()[k] == t->right.as_map()[k],
{
    assert(!t->left.as_map().dom().contains(k));
}

impl Tree {
    /* SKELETON · lookup
      1. First the milestones lemma_go_left / lemma_go_right above. Going left, t's value at k is
         left's only if right lacks k: in the union the right map wins (R3). bst() says so, but its
         bound on right fires only on a term that mentions `right.as_map().dom().contains(k)` (R4):
         each body is one assert that mentions the OTHER subtree at k. They use `t is Node` and
         `t->left` (R1).
      2. `match self`. self is a &Tree, so the fields are references: read them as *key, *val.
         Leaf: None.
      3. Node: k == *key: Some(*val). k < *key: call lemma_go_left(*self, k) in a proof block, then
         recurse with left.lookup(k); `decreases self` accepts a call on a subtree (R2). k > *key: the
         mirror, with lemma_go_right.
      Checkpoints. Without the lemma_go_left call: "postcondition not satisfied" on
      `r is Some <==> self.as_map().dom().contains(k)`, with
      ✘ `r.0 == old(self).as_map().index(old(k))` in the tree.
      Without the assert in lemma_go_left: "postcondition not satisfied" on both its ensures.
    */
    // BEGIN SPEC
    fn lookup(&self, k: u64) -> (r: Option<u64>)
        requires self.bst(),
        ensures
            r is Some <==> self.as_map().dom().contains(k),
            r is Some ==> r->0 == self.as_map()[k],
        decreases self,
    // END SPEC
    {
        match self {
            Tree::Leaf => None,
            Tree::Node { left, key, val, right } => {
                if k == *key {
                    Some(*val)
                } else if k < *key {
                    proof { lemma_go_left(*self, k); }
                    left.lookup(k)
                } else {
                    proof { lemma_go_right(*self, k); }
                    right.lookup(k)
                }
            },
        }
    }

    /* SKELETON · insert
      1. `match self` by value: the Node arm moves left and right out as Box<Tree> (W2).
      2. Leaf: a new Node with key k, val v and two Box::new(Tree::Leaf) children.
      3. k == key: the same Node with val: v.
      4. k < key: nl = (*left).insert(k, v) (R2), then rebuild with left: Box::new(nl). The new view
         is (left's map with k) united with right's map, plus key on top. That equals the old view
         with k inserted only if right lacks k, since the right map wins the union (R3): say so with
         an assert that mentions `right.as_map().dom().contains(k)` (R4).
      5. k > key: the mirror, into right. No assert about left is needed: right wins anyway (R3).
      The ensures' `==` between maps is proved key by key (R5); `assert(r.as_map() =~= …)` before
      returning r makes that step visible and is the place where a missing fact shows up.
      Checkpoints. Without the R4 assert in the k < key branch: "assertion failed" on the =~= assert
      after it. Without both asserts of the k < key branch: "postcondition not satisfied" on
      `r.as_map() == self.as_map().insert(k, v)`, with ✘ `r.as_map() =~= old(self).as_map().insert(old(k), old(v))`.
    */
    // BEGIN SPEC
    fn insert(self, k: u64, v: u64) -> (r: Tree)
        requires self.bst(),
        ensures r.bst(), r.as_map() == self.as_map().insert(k, v),
        decreases self,
    // END SPEC
    {
        match self {
            Tree::Leaf => {
                let r = Tree::Node { left: Box::new(Tree::Leaf), key: k, val: v, right: Box::new(Tree::Leaf) };
                assert(r.as_map() =~= self.as_map().insert(k, v));
                r
            },
            Tree::Node { left, key, val, right } => {
                if k == key {
                    Tree::Node { left, key, val: v, right }
                } else if k < key {
                    let nl = (*left).insert(k, v);
                    let r = Tree::Node { left: Box::new(nl), key, val, right };
                    // WHY: without this the forall in bst() about `right` never fires on k.
                    assert(!right.as_map().dom().contains(k));
                    assert(r.as_map() =~= self.as_map().insert(k, v));
                    r
                } else {
                    let nr = (*right).insert(k, v);
                    let r = Tree::Node { left, key, val, right: Box::new(nr) };
                    assert(r.as_map() =~= self.as_map().insert(k, v));
                    r
                }
            },
        }
    }

    // MILESTONE (optional: change or delete)
    // Remove the smallest key of a non-empty tree; returns (key, value, rest).
    fn remove_min(self) -> (r: (u64, u64, Tree))
        requires self.bst(), self is Node,
        ensures
            r.2.bst(),
            self.as_map().dom().contains(r.0),
            self.as_map()[r.0] == r.1,
            r.2.as_map() == self.as_map().remove(r.0),
            forall|k: u64| #[trigger] self.as_map().dom().contains(k) ==> r.0 <= k,
        decreases self,
    {
        match self {
            Tree::Leaf => { unreached() },
            Tree::Node { left, key, val, right } => {
                match *left {
                    Tree::Leaf => {
                        assert(left.as_map() =~= Map::empty());
                        assert(right.as_map() =~= self.as_map().remove(key));
                        (key, val, *right)
                    },
                    Tree::Node { .. } => {
                        let (mk, mv, nl) = (*left).remove_min();
                        let r = Tree::Node { left: Box::new(nl), key, val, right };
                        assert(!right.as_map().dom().contains(mk));
                        assert(r.as_map() =~= self.as_map().remove(mk));
                        (mk, mv, r)
                    },
                }
            },
        }
    }

    /* SKELETON · delete
      1. First the milestone remove_min above (the root case needs it). `match self` by value; the
         Leaf arm cannot happen under `self is Node`: unreached() (R1). Node: `match *left`. Leaf:
         the root is the minimum; return (key, val, *right), after asserting
         `left.as_map() =~= Map::empty()` (R5) and then that right's map is self's map without key.
         Node: recurse into *left (R2), rebuild with what is left of it, and pass its minimum mk
         up; assert that right lacks mk (R4), then the new view with =~= (R5).
      2. delete, Leaf: Leaf (removing a key that is absent changes nothing, R5).
      3. Node, k == key: if *right is a Leaf, assert right's map is Map::empty() (R5), then
         `assert(left.as_map() =~= self.as_map().remove(k))`, and return *left. Otherwise take
         (mk, mv, nr) = (*right).remove_min(), assert that left lacks mk (R4: mk is a key of right),
         make mk, mv the new root key and value with right: Box::new(nr), and assert the new view
         with =~= (R5).
      4. k < key and k > key: recurse into that side and rebuild. Unlike insert, BOTH directions
         need an assert that the OTHER side lacks k (R4): the new view must lose k, and an
         untouched side that held k would keep it in the domain. End each branch with
         `assert(r.as_map() =~= self.as_map().remove(k))` (R5).
      Checkpoints. In remove_min, without `assert(left.as_map() =~= Map::empty())`: "assertion
      failed" on the assert about right's map that follows. In delete, without the assert that
      right's map is empty: "assertion failed" on the assert about left's map that follows.
      Without the assert about left's map, the one that left lacks mk and the k > key branch's one
      that left lacks k: "assertion failed" on the =~= asserts of the remove_min branch and of the
      k > key branch. (One of these asserts alone can be left out without an error: Verus checks
      the whole function in one query, and the others make the same bst() bound fire.)
    */
    // BEGIN SPEC
    fn delete(self, k: u64) -> (r: Tree)
        requires self.bst(),
        ensures r.bst(), r.as_map() == self.as_map().remove(k),
        decreases self,
    // END SPEC
    {
        match self {
            Tree::Leaf => {
                assert(self.as_map() =~= self.as_map().remove(k));
                Tree::Leaf
            },
            Tree::Node { left, key, val, right } => {
                if k == key {
                    match *right {
                        Tree::Leaf => {
                            assert(right.as_map() =~= Map::empty());
                            assert(left.as_map() =~= self.as_map().remove(k));
                            *left
                        },
                        Tree::Node { .. } => {
                            let (mk, mv, nr) = (*right).remove_min();
                            assert(!left.as_map().dom().contains(mk));
                            let r = Tree::Node { left, key: mk, val: mv, right: Box::new(nr) };
                            assert(r.as_map() =~= self.as_map().remove(k));
                            r
                        },
                    }
                } else if k < key {
                    let nl = (*left).delete(k);
                    assert(!right.as_map().dom().contains(k));
                    let r = Tree::Node { left: Box::new(nl), key, val, right };
                    assert(r.as_map() =~= self.as_map().remove(k));
                    r
                } else {
                    let nr = (*right).delete(k);
                    assert(!left.as_map().dom().contains(k));
                    let r = Tree::Node { left, key, val, right: Box::new(nr) };
                    assert(r.as_map() =~= self.as_map().remove(k));
                    r
                }
            },
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each operation is a structural recursion (R2): match on self, recurse into the one subtree
    that can hold k, rebuild the Node (W2's shape). The other subtree cannot hold k by bst(), but
    that bound fires only on a term that mentions `other.as_map().dom().contains(k)` (R4). For a
    value it matters going left, because in the union the right map wins (R3); for delete, whose
    domain must lose k, it matters in both directions.
H2. lookup: lemma_go_left / lemma_go_right in a proof block before each recursive call (W1).
    insert: where you go left, assert that right lacks k; then prove the view with
    `assert(r.as_map() =~= self.as_map().insert(k, v))` (R5). delete: going left assert that right
    lacks k, going right that left lacks k; then `assert(r.as_map() =~= self.as_map().remove(k))`.
    delete of the root key: if right is a Leaf, assert right's map is Map::empty() and left's map is
    self's map without k, and return *left; otherwise take the minimum (mk, mv) out of right with
    remove_min, assert that left lacks mk, and make it the new root key and value. remove_min: Leaf
    arm unreached() (R1); if left is a Leaf the root is the minimum (assert left's map is
    Map::empty(), R5); else recurse into left and assert that right lacks the minimum.
H3. insert, k < key branch:
      let nl = (*left).insert(k, v);
      let r = Tree::Node { left: Box::new(nl), key, val, right };
      assert(!right.as_map().dom().contains(k));
      assert(r.as_map() =~= self.as_map().insert(k, v));
      r
    lemma_go_left's proof is one line: assert(!t->right.as_map().dom().contains(k));
*/
