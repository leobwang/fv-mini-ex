// M077 | In-order traversal of a BST is sorted | 15-20 min | Box tree, Set and Seq views, induction on a tree, helper lemma, three-part Seq split, &mut Vec accumulator
// GOAL
//   A Tree is Leaf (empty) or Node { left, key, right }: a key: u64 between a left and a right
//   subtree, each in a Box. t.keys() is the Set of its keys; t.inorder() is the Seq of its keys
//   read left to right (the left subtree's, then key, then the right subtree's). t.bst() says
//   that at every node every key of the left subtree is < key and every key of the right subtree
//   is > key. (1) Prove lemma_inorder_sorted: in a bst, t.inorder() strictly increases (for
//   indices i < j, entry i < entry j). bst is stated with keys() and the claim with inorder(), so
//   you also write a helper lemma of your own that connects the two views. (2) Implement
//   append_inorder: add self's keys in order to the end of out. old(out)@ is out's contents at
//   the start, final(out)@ its contents at the return.
//
// GUIDE
//   Entries R1–R5 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma and the function below each have a SKELETON: the order in which those entries are used.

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

proof fn lemma_inorder_in_keys(t: Tree)
    ensures
        // WHY: trigger on the entry, so the fact fires wherever an entry is mentioned and hands
        // bst's forall the `contains` term it needs. A trigger on the whole contains(..) fails.
        forall|i: int| 0 <= i < t.inorder().len() ==> t.keys().contains(#[trigger] t.inorder()[i]),
    decreases t,
{
    match t {
        Tree::Leaf => {},
        Tree::Node { left, key, right } => {
            lemma_inorder_in_keys(*left);
            lemma_inorder_in_keys(*right);
            // WHY: the verifier proves this equation when asked, but without it stated here the
            // forall over t.inorder()'s indices fails: it lacks t.inorder().len() in parts.
            assert(t.inorder() == left.inorder() + seq![key] + right.inorder());
        },
    }
}

/* SKELETON · lemma_inorder_sorted
  0. First write a helper lemma of your own, here above the SKELETON. bst speaks about keys()
     (a Set): "every k with left.keys().contains(k) is < key". The ensures speaks about
     inorder() (a Seq) at indices. Nothing yet ties an entry left.inorder()[i] to left.keys(),
     so bst's forall never fires on it (R3). The helper's ensures is a forall over the indices
     of t.inorder() that supplies that tie; derive its formula from what bst's forall needs.
     Prove it by induction like steps 1, 2a and 2c below, with the helper in place of this
     lemma.                                                                         R1, R2, R3, R4
  1. Between `// END SPEC` and the body's `{`, add `decreases t,`.                            R1
  2. `match t`. Leaf: nothing (an empty sequence has no pair i < j).
     Node { left, key, right }: in proof code the fields are values, and *left is the subtree.
       a. The induction hypotheses: this lemma on each subtree. They order a pair i < j that
          lies inside one subtree. Their `requires` holds: bst includes left.bst() and
          right.bst().                                                                        R1
       b. The bridge: your helper on each subtree. With bst's two foralls it puts every left
          entry below key and every right entry above key.                             R3, R4, W1
       c. The split: assert that t.inorder() equals its three parts. That supplies the
          length of t.inorder() in terms of the parts, which a forall over its indices needs;
          then each index lies in the left part, at key, or in the right part, and the
          verifier does the case split on i and j by itself.                                  R2
  Checkpoints (measured on the solution). Delete `decreases t,`: "recursive function must have
  a decreases clause", before verification starts. Delete either step 2a call, either step 2b
  call, or the step 2c assert: "postcondition not satisfied" on the ensures
  `forall|i: int, j: int| … t.inorder()[i] < t.inorder()[j]`. Delete the helper's own split
  assert: "postcondition not satisfied" on the helper's ensures.
*/
// BEGIN SPEC
proof fn lemma_inorder_sorted(t: Tree)
    requires
        t.bst(),
    ensures
        forall|i: int, j: int| 0 <= i < j < t.inorder().len() ==> t.inorder()[i] < t.inorder()[j],
// END SPEC
    decreases t,
{
    match t {
        Tree::Leaf => {},
        Tree::Node { left, key, right } => {
            lemma_inorder_sorted(*left);
            lemma_inorder_sorted(*right);
            // WHY: the induction hypotheses order pairs inside one subtree only; across key, bst's
            // foralls need left.keys().contains(..) terms, which the helper supplies.
            lemma_inorder_in_keys(*left);
            lemma_inorder_in_keys(*right);
            assert(t.inorder() == left.inorder() + seq![key] + right.inorder());
        },
    }
}

impl Tree {
    /* SKELETON · append_inorder
      1. Between `// END SPEC` and the body's `{`, add the measure: each recursive call must be
         on a smaller tree. On `&self` the measure is the tree itself.                       R5
      2. `match self`. Leaf: nothing (old(out)@ followed by an empty sequence is old(out)@).
         Node { left, key, right } (here left: &Box<Tree>, key: &u64): three moves that build
         self.inorder() at the end of out, in the order of its definition. A recursive call's
         old(out) is out as it stands at that call, and its `ensures` says what it appended.  R5
      3. After the last move: nothing. The verifier regroups the three appended pieces into
         self.inorder() by itself.
      Checkpoints (measured on the solution). Delete the measure: "recursive function must have
      a decreases clause", before verification starts. Delete the key's push, or either
      recursive call: "postcondition not satisfied" on `final(out)@ == old(out)@ + self.inorder()`.
    */
    // BEGIN SPEC
    fn append_inorder(&self, out: &mut Vec<u64>)
        ensures
            final(out)@ == old(out)@ + self.inorder(),
    // END SPEC
        decreases self,
    {
        match self {
            Tree::Leaf => {},
            Tree::Node { left, key, right } => {
                left.append_inorder(out);
                out.push(*key);
                right.append_inorder(out);
            },
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The induction hypothesis (R1) orders two entries of the same subtree, but not a left entry
    against key or against a right entry. bst has those comparisons, as foralls over
    left.keys().contains(k) and right.keys().contains(k), and they fire only at such `contains`
    terms (R3). Which fact about each entry of left.inorder() would produce one?
H2. The helper says that every entry of t.inorder() is a member of t.keys(), with the trigger on
    the entry (R4). It needs no requires and is proved by induction like the main lemma: calls
    on both subtrees, then the three-part split (R1, R2). In the main lemma's Node arm: the
    induction hypotheses on both subtrees (R1), the helper on both subtrees (R4, W1), then the
    split (R2). append_inorder (R5): a measure, then the left subtree, the key and the right
    subtree, in the order of inorder's definition.
H3. The helper's statement (the key line):
        proof fn lemma_inorder_in_keys(t: Tree)
            ensures
                forall|i: int| 0 <= i < t.inorder().len() ==> t.keys().contains(#[trigger] t.inorder()[i]),
*/
