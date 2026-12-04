// H037 | Order-statistic tree: select and rank | 1-2 h | augmented Box tree, cached subtree size, select, rank, three-way Seq concat, assert forall with a lemma, strengthened recursive contract, u64 size bound
// GOAL
//   A binary search tree (bst()) of u64 keys whose nodes cache `size`, their subtree's key count
//   (sized()). Implement size; select(i), the key at position i of inorder() (the keys left to
//   right); rank(k), the number of keys below k; insert(k). Go down one path, by the sizes.
//
// GUIDE
//   Entries R1–R5 and W1: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The four functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
enum Tree {
    Leaf,
    Node { left: Box<Tree>, key: u64, size: u64, right: Box<Tree> },
}

impl Tree {
    spec fn keys(self) -> Set<u64>
        decreases self,
    {
        match self {
            Tree::Leaf => Set::empty(),
            Tree::Node { left, key, right, .. } => left.keys().union(right.keys()).insert(key),
        }
    }

    spec fn inorder(self) -> Seq<u64>
        decreases self,
    {
        match self {
            Tree::Leaf => seq![],
            Tree::Node { left, key, right, .. } => left.inorder() + seq![key] + right.inorder(),
        }
    }

    spec fn bst(self) -> bool
        decreases self,
    {
        match self {
            Tree::Leaf => true,
            Tree::Node { left, key, right, .. } => {
                &&& left.bst()
                &&& right.bst()
                &&& forall|k: u64| #[trigger] left.keys().contains(k) ==> k < key
                &&& forall|k: u64| #[trigger] right.keys().contains(k) ==> k > key
            },
        }
    }

    spec fn sized(self) -> bool
        decreases self,
    {
        match self {
            Tree::Leaf => true,
            Tree::Node { left, size, right, .. } => {
                &&& left.sized()
                &&& right.sized()
                &&& size == self.inorder().len()
            },
        }
    }
}
// END SPEC

// MILESTONE (optional: change or delete)
// Every position of inorder() holds a key of keys().
proof fn lemma_inorder_in_keys(t: Tree, j: int)
    requires 0 <= j < t.inorder().len(),
    ensures t.keys().contains(t.inorder()[j]),
    decreases t,
{
    match t {
        Tree::Leaf => {},
        Tree::Node { left, right, .. } => {
            let n = left.inorder().len() as int;
            if j < n {
                lemma_inorder_in_keys(*left, j);
            } else if j > n {
                lemma_inorder_in_keys(*right, j - n - 1);
            }
        },
    }
}

impl Tree {
    /* SKELETON · size
      1. `match self`. A Leaf has no keys. A Node's answer is its cached field, read as `*size`
         (self is a reference here, so the fields are references): sized() is the fact that
         makes that field equal to inorder().len().                                         R1
      Checkpoints (measured on the solution). Returning 0 in the Node arm: "postcondition not
      satisfied" on `r == self.inorder().len()`.
    */
    // BEGIN SPEC
    fn size(&self) -> (r: u64)
        requires self.sized(),
        ensures r == self.inorder().len(),
    // END SPEC
    {
        match self {
            Tree::Leaf => 0,
            Tree::Node { size, .. } => *size,
        }
    }

    /* SKELETON · select
      1. Leaf: the arm cannot happen, since i < inorder().len() == 0. Write unreached() (any
         u64 also verifies there).                                                            R2
      2. Node: n = left.size(), the function above. inorder() is left's keys, then key, then
         right's keys, so position i lies in left when i < n, is key when i == n, and lies in
         right otherwise, at a shifted position. Recurse into that side; `decreases self`
         accepts a call on a subtree.                                                         R2
      3. Nothing else: the verifier indexes a three-way `+` of sequences by itself.
      Checkpoints (measured on the solution). Recursing into right with i - n (one too many):
      "precondition not satisfied" at that call, and "postcondition not satisfied" on
      `r == self.inorder()[i as int]`.
    */
    // BEGIN SPEC
    fn select(&self, i: u64) -> (r: u64)
        requires self.sized(), i < self.inorder().len(),
        ensures r == self.inorder()[i as int],
        decreases self,
    // END SPEC
    {
        match self {
            Tree::Leaf => unreached(),
            Tree::Node { left, key, right, .. } => {
                let n = left.size();
                if i < n {
                    left.select(i)
                } else if i == n {
                    *key
                } else {
                    right.select(i - n - 1)
                }
            },
        }
    }

    /* SKELETON · rank
      1. First the milestone lemma_inorder_in_keys above. Its proof is an induction on the tree
         (decreases t): split j against the length of left.inorder() as select does, and call
         the lemma on the side that holds position j. Position n is key itself: no call.      R3
      2. rank, Leaf: 0. Node: n = left.size().
      3. k <= key: the answer is left.rank(k). Positions below n are covered by that call's
         ensures, and position n holds key >= k. Positions in the right part hold keys > key,
         but bst() says so about right.keys(), not about positions of inorder(). Prove the
         right part, the positions n < j < self.inorder().len(), with an assert forall whose
         `by` block calls the lemma on right, at the position of right that matches (work out
         the shift). Here self is a reference, so `right` is a `&Box<Tree>` and the subtree
         the lemma takes is `**right`.                                                  R4, R2
      4. k > key: the answer is n + 1 + right.rank(k); right.rank's ensures bounds it, so the
         addition cannot overflow. Now the left part, 0 <= j < n, needs the same kind of
         assert forall, with the lemma on `**left`.                                           W1
      Checkpoints (measured on the solution). Without the step-3 assert forall: "postcondition
      not satisfied" on the third ensures, with ✘ `old(self).inorder().index(j) >= old(k)`.
      With its `by` block empty: "assertion failed" on the assert forall. Without the step-4
      assert forall: "postcondition not satisfied" on the second ensures, with
      ✘ `old(self).inorder().index(j) < old(k)`. In the lemma, without either recursive call:
      "postcondition not satisfied" on its ensures.
    */
    // BEGIN SPEC
    fn rank(&self, k: u64) -> (r: u64)
        requires self.bst(), self.sized(),
        ensures
            r <= self.inorder().len(),
            forall|j: int| 0 <= j < r ==> #[trigger] self.inorder()[j] < k,
            forall|j: int| r <= j < self.inorder().len() ==> #[trigger] self.inorder()[j] >= k,
        decreases self,
    // END SPEC
    {
        match self {
            Tree::Leaf => 0,
            Tree::Node { left, key, right, .. } => {
                let n = left.size();
                if k <= *key {
                    let r = left.rank(k);
                    // WHY: bst() bounds right.keys(), not positions; the lemma turns position
                    // j - n - 1 of right into a key of right.
                    assert forall|j: int| n < j < self.inorder().len() implies self.inorder()[j] >= k by {
                        lemma_inorder_in_keys(**right, j - n - 1);
                    }
                    r
                } else {
                    let r = right.rank(k);
                    assert forall|j: int| 0 <= j < n implies self.inorder()[j] < k by {
                        lemma_inorder_in_keys(**left, j);
                    }
                    n + 1 + r
                }
            },
        }
    }

    // MILESTONE (optional: change or delete)
    // insert, with one more ensures: the length grows by at most one.
    fn insert_len(self, k: u64) -> (r: Tree)
        requires self.bst(), self.sized(), self.inorder().len() < u64::MAX,
        ensures
            r.bst(), r.sized(), r.keys() == self.keys().insert(k),
            r.inorder().len() <= self.inorder().len() + 1,
        decreases self,
    {
        match self {
            Tree::Leaf => Tree::Node { left: Box::new(Tree::Leaf), key: k, size: 1, right: Box::new(Tree::Leaf) },
            Tree::Node { left, key, size, right } => {
                if k == key {
                    Tree::Node { left, key, size, right }
                } else if k < key {
                    let nl = (*left).insert_len(k);
                    // WHY: this sum fits in u64 only because the call's ensures bounds nl's length.
                    let s = nl.size() + right.size() + 1;
                    Tree::Node { left: Box::new(nl), key, size: s, right }
                } else {
                    let nr = (*right).insert_len(k);
                    let s = left.size() + nr.size() + 1;
                    Tree::Node { left, key, size: s, right: Box::new(nr) }
                }
            },
        }
    }

    /* SKELETON · insert
      1. The plan is H036's insert without values: `match self` by value. Leaf: a new Node with
         two Leaf children and size 1. k == key: the same tree. k < key: insert into *left,
         then rebuild with Box::new; k > key: the mirror. Every rebuilt Node gets a fresh size,
         the new child's size() + the other child's size() + 1.                               R1
      2. That size is a u64 sum, so it needs a bound. The verifier knows the recursive call's
         result only through the callee's ensures, and insert's ensures says nothing about
         length. So recurse in the milestone insert_len above, whose ensures also bounds the
         new length, and let insert call it.                                                  R5
      3. bst(), sized() and the new key set come by themselves: the verifier unfolds keys() and
         bst() one level, and the unfolded `right.keys().contains(k)` terms make bst()'s bounds
         fire.
      Checkpoints (measured on the solution). Without the length clause in insert_len's ensures
      (or recursing in insert itself, with nothing else changed): "possible arithmetic
      underflow/overflow" on both size sums, with ✘ `tmp% + tmp% < 18446744073709551616`.
      The ✘ shows the first `+` of the sum as written: `nl.size() + 1 + right.size()` gives
      ✘ `tmp% + 1 < 18446744073709551616` instead.
    */
    // BEGIN SPEC
    fn insert(self, k: u64) -> (r: Tree)
        requires self.bst(), self.sized(), self.inorder().len() < u64::MAX,
        ensures r.bst(), r.sized(), r.keys() == self.keys().insert(k),
        decreases self,
    // END SPEC
    {
        self.insert_len(k)
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. select and rank go down like H036's lookup, but by position: n = left.size() splits
    inorder() into left's keys, key, and right's keys (R2). rank's ensures talks about
    positions and bst() about keys: the milestone lemma links the two (R3), and an assert
    forall applies it at every position of one subtree (R4, W1). insert recurses through a
    helper whose ensures also bounds the new length, so the new size fits in u64 (R5).
H2. Lemma: decreases t; split j against left.inorder().len() and recurse into that side.
    rank: if k <= key return left.rank(k), and prove the positions of the right subtree with an
    assert forall that calls the lemma on right; else return n + 1 + right.rank(k), and prove the
    positions of the left subtree the same way with the lemma on left. insert_len: H036's insert
    with size = (new child).size() + (other child).size() + 1; insert returns self.insert_len(k).
H3. rank, k <= key:
      let r = left.rank(k);
      assert forall|j: int| n < j < self.inorder().len() implies self.inorder()[j] >= k by {
          lemma_inorder_in_keys(**right, j - n - 1);
      }
      r
    insert_len, k < key:
      let nl = (*left).insert_len(k);
      let s = nl.size() + right.size() + 1;
      Tree::Node { left: Box::new(nl), key, size: s, right }
*/
