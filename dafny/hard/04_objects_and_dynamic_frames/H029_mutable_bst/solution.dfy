// H029 | Mutable binary search tree with object nodes | 40-75 min | nullable class types, recursive Valid, decreases Repr, disjoint footprints, set-valued decreases, iterative descent
// GOAL
//   Implement a set of ints as a binary search tree (BST) of TNode objects. A node holds a key
//   and two links, left and right, of the nullable type TNode? (a TNode, or null). A node's
//   ghost Contents (a set<int>) is the set of keys in its subtree (the node and every node below
//   it), and its ghost Repr (its footprint, a set<object>) holds the node and every node below
//   it. A Tree object owns the nodes from root down (root is null when the tree is empty) and
//   exposes its own Contents and Repr; clients, including the frozen Client, reason only about
//   those and the contracts.
//   Both Valid() predicates (the class invariants) have frozen ensures that say what a BST is:
//   each child is in Repr, has a strictly smaller footprint (A < B: A is a proper subset of B)
//   and is Valid() itself; every key on the left is below key and every key on the right above
//   it; Contents is left's keys, key, and right's keys. YOU write both bodies: they must imply
//   those ensures and also hold what the methods need to keep the tree in shape. `decreases
//   Repr` says each call to a child's Valid() is on a strictly smaller footprint.
//   Implement the TNode constructor (a single node), Tree's constructor (the empty tree),
//   Tree.Insert(k) through a recursive TNode.Insert (a milestone), and two queries that are
//   LOOPS walking down from root: Contains(k) and Min() (the least key). Rules, checked in
//   review: the compiled code of Contains and Min calls no method or function you write (no
//   recursion; a ghost function in an invariant, such as the milestone LeftmostKey, is fine),
//   every function or predicate you add is ghost, and the only compiled fields are key, left,
//   right and root. A !! B means the sets A and B have no element in common.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
class TNode {
  var key: int
  var left: TNode?
  var right: TNode?
  ghost var Contents: set<int>
  ghost var Repr: set<object>
// END SPEC

/* SKELETON · Valid (TNode)
  Valid() is the node's invariant: every method on a node requires it and must give it back,
  and Tree's Valid() calls root.Valid(). Its frozen ensures say what a BST is. Dafny does not
  assume a predicate's ensures inside its own body: the body must imply each of them, and it
  must also hold the footprint facts that Insert needs and the ensures leave out. It is
  M048's recursive Valid with two links instead of one. Five parts, in this order (&& is
  short-circuit: a conjunct may read a child's fields only after an earlier conjunct has put
  the child in Repr):
  1. Footprint: this is in Repr.
  2. Each child, in one null-guarded conjunct per child (child != null ==> …): everything
     M048's Valid says about next, said about the child. With part 1 it gives the ensures'
     strict left.Repr < Repr with no assert, and it also keeps left.Insert(k) from writing
     this node.                                                                      (M048)
  3. One more footprint fact, about the two children together, when both exist. To find
     it, ask which objects right.Insert(k) may write, and in which objects left's Valid(),
     Contents and Repr are stored.                                                       R1
  4. Order: the ensures' two foralls, one per child.                                    R2
  5. Contents: the ensures' equation.
  Checkpoints, each measured by deleting one part from the solution ("postcondition" below
  is "a postcondition could not be proved on this return path", and "on X" names the part
  that the related location points to). Callers keep the frozen ensures even when the body
  is wrong, so the errors land in Valid itself or in TNode.Insert:
    without part 1: 2 errors. "decreases clause might not decrease" at left.Valid() in
      Valid, and a postcondition on the ensures Valid() ==> this in Repr.
    without part 2's left in Repr: 1, "insufficient reads clause to read field" at
      left.Repr in Valid.
    without part 2's left.Repr <= Repr: 1, "decreases clause might not decrease" at
      left.Valid() in Valid.
    without part 2's this !in left.Repr: 2. The same decreases error, and a postcondition
      in TNode.Insert on left.Valid().
    left.Repr < Repr in place of left.Repr <= Repr && this !in left.Repr: 1, that
      postcondition in TNode.Insert on left.Valid() (left.Insert(k) may write this node).
    without part 2's left.Valid(): 1, a postcondition on the ensures' left.Valid().
    without part 3: 2, both postconditions in TNode.Insert, on left.Repr <= Repr and on
      this !in left.Repr.
    without the left order, the right order or part 5: 1 each, a postcondition on that
      ensures.
*/

// BEGIN SPEC
  ghost predicate Valid()
    reads this, Repr
    decreases Repr
    ensures Valid() ==> this in Repr
    ensures Valid() && left != null ==>
              left in Repr && left.Repr < Repr && left.Valid() &&
              (forall x :: x in left.Contents ==> x < key)
    ensures Valid() && right != null ==>
              right in Repr && right.Repr < Repr && right.Valid() &&
              (forall x :: x in right.Contents ==> key < x)
    ensures Valid() ==>
              Contents == (if left == null then {} else left.Contents) + {key} +
                          (if right == null then {} else right.Contents)
// END SPEC
  {
    this in Repr &&
    (left != null ==>
       left in Repr && left.Repr <= Repr && this !in left.Repr && left.Valid()) &&
    (right != null ==>
       right in Repr && right.Repr <= Repr && this !in right.Repr && right.Valid()) &&
    (left != null && right != null ==> left.Repr !! right.Repr) &&
    (left != null ==> forall x :: x in left.Contents ==> x < key) &&
    (right != null ==> forall x :: x in right.Contents ==> key < x) &&
    Contents == (if left == null then {} else left.Contents) + {key} +
                (if right == null then {} else right.Contents)
  }

/* SKELETON · ? (the TNode constructor: it has no name)
  1. The concrete fields: key is k, and both children are null.
  2. The ghost fields: Contents is {k}, and Repr holds only this (new, so fresh(Repr) holds).
  Checkpoints ("postcondition" is "a postcondition could not be proved on this return path").
  Without Repr := {this}: 2 errors, a postcondition on Valid's this in Repr and one on
  fresh(Repr). Without left := null: 2, on the left part's left in Repr and this !in
  left.Repr (a field the constructor never assigns has no known value, not null). Without
  Contents := {k}: 1, on Valid's Contents part.
*/

// BEGIN SPEC
  constructor (k: int)
    ensures Valid() && fresh(Repr) && Contents == {k}
// END SPEC
  {
    key := k;
    left := null;
    right := null;
    Contents := {k};
    Repr := {this};
  }

/* SKELETON · Insert (TNode, the milestone below; Tree.Insert calls it)
  1. k < key, no left child: make a new node holding k and link it as left.
     k < key, a left child: the recursive call on left. Its decreases and its modifies
     clause follow from Valid (its ensures and part 2), with no assert.               (M048)
  2. In both cases repair the footprint afterwards, as M048's Append does. Which objects
     must Repr take in: the new node only, or more? (The constructor promises only
     fresh(Repr); a recursive call may grow left.Repr.)
     right's Valid() and the order then survive with no assert, provided Valid's part 3
     is right.                                                                           R1
  3. key < k: the mirror image on the right. k == key: nothing to do, k is already there.
  4. In every case, the ghost update of Contents.
  fresh(Repr - old(Repr)) needs no assert: every object added to Repr came from a new node
  or from the fresh part of a child's footprint.
  Checkpoints. Without the Repr update of step 2: 1 error, "a postcondition could not be
  proved on this return path" on Valid's left in Repr. Repr := Repr + {left} instead: 1,
  on left.Repr <= Repr. Without step 4: 1, on Valid's Contents part.
*/

  // MILESTONE (optional: change or delete; keep the name Insert: Client uses it)
  // Insert k into this node's subtree, by recursion on the side where k belongs.
  method Insert(k: int)
    requires Valid()
    modifies Repr
    decreases Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Contents == old(Contents) + {k}
  {
    if k < key {
      if left == null {
        var n := new TNode(k);
        left := n;
      } else {
        left.Insert(k);
      }
      Repr := Repr + left.Repr;
    } else if key < k {
      if right == null {
        var n := new TNode(k);
        right := n;
      } else {
        right.Insert(k);
      }
      Repr := Repr + right.Repr;
    }
    Contents := Contents + {k};
  }

/* SKELETON · LeftmostKey (TNode, a milestone; Min may use it)
  A ghost function: specs, invariants and asserts may use it, compiled code may not.
  1. No left child: key. Otherwise the recursive call left.LeftmostKey(). Its requires
     (left.Valid()), its reads (left.Repr lies inside Repr) and its decreases (left.Repr <
     Repr) all come from Valid's ensures. No assert needed.
  2. The ensures needs no lemma: Dafny proves a function's ensures with that ensures known
     at the recursive call, and Valid's order and Contents ensures do the rest (key is above
     every key on the left and below every key on the right).
  Checkpoint. The stub (key alone): 1 error, "a postcondition could not be proved on this
  return path", once your Valid is in place.
*/

  // MILESTONE (optional: change or delete)
  // The key at the end of the left links: the least key of the subtree.
  ghost function LeftmostKey(): int
    requires Valid()
    reads this, Repr
    decreases Repr
    ensures LeftmostKey() in Contents && forall x :: x in Contents ==> LeftmostKey() <= x
  {
    if left == null then key else left.LeftmostKey()
  }
}

// BEGIN SPEC
class Tree {
  var root: TNode?
  ghost var Contents: set<int>
  ghost var Repr: set<object>
// END SPEC

/* SKELETON · Valid (Tree)
  M048's LinkedStack.Valid with root for head: one case for the empty tree, one for a tree
  with a root node. The ensures are frozen; the body must imply them and also hold the two
  footprint facts that Insert needs.
  1. Footprint: this is in Repr.
  2. root == null: Contents is empty.
  3. root != null: everything LinkedStack.Valid says about head, said about root. Mind the
     order: the call root.Valid() reads root.Repr, and Tree's Valid may read only this and
     Repr.
  Checkpoints, each measured by deleting one part from the solution:
    without part 1, part 2 or Contents == root.Contents: 1 error each, "a postcondition
      could not be proved on this return path" on the matching ensures.
    without root.Repr <= Repr: 3. "insufficient reads clause to invoke function" at
      root.Valid() in Valid; in Tree.Insert, "call might violate context's modifies clause"
      at root.Insert(k) and a postcondition on fresh(Repr - old(Repr)).
    without this !in root.Repr: 1, "target object might be null" at Repr := Repr +
      root.Repr in Tree.Insert (root.Insert(k) may then write this.root).
*/

// BEGIN SPEC
  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
    ensures Valid() && root == null ==> Contents == {}
    ensures Valid() && root != null ==>
              root in Repr && root.Valid() && Contents == root.Contents
// END SPEC
  {
    this in Repr &&
    (root == null ==> Contents == {}) &&
    (root != null ==>
       root in Repr && root.Repr <= Repr && this !in root.Repr &&
       root.Valid() && Contents == root.Contents)
  }

/* SKELETON · ? (the Tree constructor: it has no name)
  1. An empty tree: root is null, Contents is {}, Repr holds only this.
  Checkpoints. Without root := null: 1 "a postcondition could not be proved on this return
  path", on Valid's root in Repr. Without Contents := {}: 1, on Valid's root == null case.
  Without the Repr assignment: 2, on Valid's this in Repr and on fresh(Repr).
*/

// BEGIN SPEC
  constructor ()
    ensures Valid() && fresh(Repr) && Contents == {}
// END SPEC
  {
    root := null;
    Contents := {};
    Repr := {this};
  }

/* SKELETON · Insert (Tree)
  1. Empty tree: root is a new node holding k. Otherwise the milestone on root; its
     requires comes from Valid.                                                       (M048)
  2. Either way, repair Repr as in TNode.Insert, and take Contents from root.
     this !in root.Repr survives with no assert: this is not fresh, and root's footprint
     grew only by fresh objects. fresh(Repr - old(Repr)) holds for the same reason.
  Checkpoints. Without the Repr update: 2 errors, "a postcondition could not be proved on
  this return path" on Valid's root in Repr and root.Repr <= Repr. Repr := Repr + {root}
  instead: 1, on root.Repr <= Repr. Without the Contents update: 1, on Valid's
  Contents == root.Contents.
*/

// BEGIN SPEC
  method Insert(k: int)
    requires Valid()
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Contents == old(Contents) + {k}
// END SPEC
  {
    if root == null {
      var n := new TNode(k);
      root := n;
    } else {
      root.Insert(k);
    }
    Repr := Repr + root.Repr;
    Contents := root.Contents;
  }

/* SKELETON · Contains
  A loop that walks one path down from root, like R5's walk along a chain.
  1. A local n of the nullable type, starting at root; loop while n is not null.
  2. Invariant 1: the current node, when there is one, keeps its invariant. Its shape is
     n != null ==> (…).                                                                  R4
     (Nothing relating n.Repr to Repr is needed: Contains writes nothing, so Valid() stays
     known.)
  3. Invariant 2: the question about the whole tree is the same question about the subtree
     still to search, and "no" once nothing is left. Its shape is k in Contents <==> (…). R5
  4. The measure: the part of the tree still to search, as a set of objects. Mind null.  R3
  5. The body: three cases on k against n.key: found it, go left, go right. n.Valid()'s
     order ensures (R2) say why the side you skip cannot hold k. No assert or lemma call
     needed.
  6. After the loop n is null, so invariant 2 says k is not in Contents: return false.
  Checkpoints. Without invariant 1: 3 errors, "decreases expression might not decrease" at
  the while, invariant 2 "could not be proved to be maintained by the loop", and "a
  postcondition could not be proved on this return path" at return true. Without
  invariant 2: 1, that postcondition at return false. Without the decreases: "cannot prove
  termination; try supplying a decreases clause for the loop". A measure with no null case,
  decreases n.Repr: 2, "decreases expression might not decrease" and "target object might be
  null".
  decreases n: 1, "decreases expression might not decrease".
*/

// BEGIN SPEC
  method Contains(k: int) returns (b: bool)
    requires Valid()
    ensures b <==> k in Contents
// END SPEC
  {
    var n := root;
    while n != null
      invariant n != null ==> n.Valid()
      invariant k in Contents <==> (n != null && k in n.Contents)
      decreases if n == null then {} else n.Repr
    {
      if k == n.key {
        return true;
      } else if k < n.key {
        n := n.left;
      } else {
        n := n.right;
      }
    }
    return false;
  }

/* SKELETON · Min
  W1's walk, mirrored: follow left links to the end (the least key, not the largest).
  1. root is not null, with no test: Contents != {} and one of Valid's ensures rule null
     out. Declare n with the non-null type, starting at root, so that the guard can read
     n.left with no null test.                                                           R4
  2. Loop while n has a left child; each pass moves n to it.
  3. Invariant 1, two facts: the current node keeps its invariant, and its keys are keys
     of the tree (so the answer, one of n's keys, is in Contents).                        R4
  4. Invariant 2: W1's invariant, turned around. Every key of the tree is either in n's
     subtree or on the side of n.key that the walk has left behind; which side is that when
     the walk goes left? One pass keeps it by n.Valid()'s order ensures.             W1, R2
  5. The measure: n's footprint (n is never null here).                                  R3
  6. After the loop, m is n's key: n has no left child, so by the order ensures it is the
     least key of n's subtree. No assert needed.
  Or, with the milestone LeftmostKey: invariant 1 is n's invariant alone, and invariant 2
  says that n's leftmost key is root's; after the loop n.key is n.LeftmostKey() (its body
  unfolds) and LeftmostKey's ensures at root give both postconditions.
  Checkpoints. var n := root (so n has type TNode?): 1 error, "target object might be null"
  at n.Valid() in invariant 1 (not at the guard). Without n.Valid() in invariant 1: 5
  errors, "decreases expression might not decrease" at the while, both invariants "could
  not be proved to be maintained by the loop", and two "a postcondition could not be proved
  on this return path", on m in Contents and on the forall. Without the second fact of
  invariant 1: 1, that postcondition on m in Contents. Without invariant 2: 1, on the
  forall. Without the decreases: "cannot prove termination; try supplying a decreases
  clause for the loop".
*/

// BEGIN SPEC
  method Min() returns (m: int)
    requires Valid() && Contents != {}
    ensures m in Contents && forall x :: x in Contents ==> m <= x
// END SPEC
  {
    var n: TNode := root;
    while n.left != null
      invariant n.Valid() && n.Contents <= Contents
      invariant forall x :: x in Contents ==> x in n.Contents || n.key < x
      decreases n.Repr
    {
      n := n.left;
    }
    m := n.key;
  }
}

// BEGIN SPEC
method Client()
{
  var b := new Tree();
  var s := new Tree();
  b.Insert(5);
  s.Insert(3);
  b.Insert(2);
  var c := b.Contains(2);
  var d := b.Contains(3);
  var m := b.Min();
  assert c && !d && m == 2;
  assert b.Valid() && b.Contents == {2, 5};
  assert s.Valid() && s.Contents == {3};
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. TNode.Valid is M048's recursive Valid with two children: the ensures already list most of
    it. Add what they leave out: this outside each child's footprint (M048) and disjoint
    sibling footprints (R1). TNode.Insert is M048's Append with a three-way split on k against
    key. Contains and Min are loops whose measure is the current node's footprint (R3), with
    "the current node is valid" as an invariant (R4) and one invariant that carries the answer
    (R5 for Contains, W1 mirrored for Min).
H2. Valid: for each child, (child != null ==> child in Repr && child.Repr <= Repr &&
    this !in child.Repr && child.Valid()); then left.Repr !! right.Repr when both exist; then
    the two order foralls; then Contents == L + {key} + R. Insert: create or recurse on the
    side of k, then Repr := Repr + child.Repr, and Contents := Contents + {k} at the end.
    LeftmostKey: recurse on left. Contains: R4's invariant with a null guard, R5's invariant
    with k for v and Contents for b.Vals, and R3's measure. Min: a non-null local n, R4's
    invariant plus n.Contents <= Contents, W1's invariant with the comparison turned around,
    and n.Repr as the measure.
H3. TNode.Valid:
      this in Repr &&
      (left != null ==> left in Repr && left.Repr <= Repr && this !in left.Repr && left.Valid()) &&
      (right != null ==> right in Repr && right.Repr <= Repr && this !in right.Repr && right.Valid()) &&
      (left != null && right != null ==> left.Repr !! right.Repr) &&
      (left != null ==> forall x :: x in left.Contents ==> x < key) &&
      (right != null ==> forall x :: x in right.Contents ==> key < x) &&
      Contents == (if left == null then {} else left.Contents) + {key} +
                  (if right == null then {} else right.Contents)
    TNode.Insert: if k < key { if left == null { var n := new TNode(k); left := n; }
      else { left.Insert(k); } Repr := Repr + left.Repr; } else if key < k { the mirror }
      Contents := Contents + {k};
    LeftmostKey: if left == null then key else left.LeftmostKey()
    Tree.Valid: this in Repr && (root == null ==> Contents == {}) && (root != null ==>
      root in Repr && root.Repr <= Repr && this !in root.Repr && root.Valid() &&
      Contents == root.Contents)
    Tree.Insert: as TNode.Insert's left case with root for left, then Contents := root.Contents;
    Contains: var n := root;
      while n != null
        invariant n != null ==> n.Valid()
        invariant k in Contents <==> (n != null && k in n.Contents)
        decreases if n == null then {} else n.Repr
      { if k == n.key { return true; } else if k < n.key { n := n.left; } else { n := n.right; } }
      return false;
    Min: var n: TNode := root;
      while n.left != null
        invariant n.Valid() && n.Contents <= Contents
        invariant forall x :: x in Contents ==> x in n.Contents || n.key < x
        decreases n.Repr
      { n := n.left; }
      m := n.key;
*/
