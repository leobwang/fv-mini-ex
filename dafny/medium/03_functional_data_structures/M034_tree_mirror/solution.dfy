// M034 | Tree mirror | 15-20 min | generic tree, structural induction, seq lemmas
// GOAL
//   Write Mirror (swap children everywhere, as its two ensures say). Prove it is an involution
//   (Mirror(Mirror(t)) == t), preserves Size, and reverses the in-order traversal. The lemmas carry
//   {:induction false} (no automatic induction), so each proof makes its own recursive calls.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each function and lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Mirror
  1. One case per constructor: `match t`, as the guide's Neg and Post do for BTree.          R1
  2. Leaf: the mirror of an empty tree is empty (the first ensures asks exactly that).
  3. Node(l, x, r): a new Node whose left child is the mirror of r and whose right child is
     the mirror of l; x stays in the middle. Both children are mirrored recursively (the
     second ensures asks exactly that).                                                     R1
  4. Test it on a concrete tree, as in R1_example: a lemma with an assert on
     Mirror(Node(Node(Leaf, 1, Leaf), 2, Leaf)). The verifier unfolds Mirror all the way.  R1
  Checkpoints. Not swapping (Node(Mirror(l), x, Mirror(r))), or swapping without recursion
  (Node(r, x, l)): one error, "a postcondition could not be proved on this return path", at
  the Node case of Mirror, related location the second ensures. The three lemmas still verify:
  they use Mirror's ensures, not its body, so Mirror is the only place that reports it.
*/

// BEGIN SPEC
datatype Tree<T> = Leaf | Node(left: Tree<T>, val: T, right: Tree<T>)

function Size<T>(t: Tree<T>): nat
{
  match t
  case Leaf => 0
  case Node(l, _, r) => Size(l) + 1 + Size(r)
}

function Inorder<T>(t: Tree<T>): seq<T>
{
  match t
  case Leaf => []
  case Node(l, x, r) => Inorder(l) + [x] + Inorder(r)
}

function RevSeq<T>(s: seq<T>): seq<T>
{
  if |s| == 0 then [] else RevSeq(s[1..]) + [s[0]]
}

function Mirror<T>(t: Tree<T>): Tree<T>
  ensures t.Leaf? ==> Mirror(t).Leaf?
  ensures t.Node? ==> Mirror(t) == Node(Mirror(t.right), t.val, Mirror(t.left))
// END SPEC
{
  match t
  case Leaf => Leaf
  case Node(l, x, r) => Node(Mirror(r), x, Mirror(l))
}

/* SKELETON · MirrorMirror
  1. Structural induction: `match t`, one case per constructor.                            R1
  2. Leaf: nothing to do. Mirror(Mirror(Leaf)) unfolds to Leaf by itself.
  3. Node(l, _, r): Mirror(Mirror(t)) unfolds two levels by itself to a Node built from
     Mirror(Mirror(l)) and Mirror(Mirror(r)). Call the lemma on each subtree (W1's shape).  R1, W1
  Checkpoints. Without either recursive call: one error, "a postcondition could not be proved
  on this return path", on the ensures (reported at the Node case).
*/

// BEGIN SPEC
lemma {:induction false} MirrorMirror<T>(t: Tree<T>)
  ensures Mirror(Mirror(t)) == t
// END SPEC
{
  match t
  case Leaf =>
  case Node(l, _, r) => MirrorMirror(l); MirrorMirror(r);
}

/* SKELETON · SizeMirror
  1. Structural induction: `match t`; Leaf needs nothing.                                  R1
  2. Node(l, _, r): Size(Mirror(t)) unfolds to Size(Mirror(r)) + 1 + Size(Mirror(l)). Call the
     lemma on each subtree (R1_tips's shape).                                               R1
  Checkpoints. Without either recursive call: one error, "a postcondition could not be proved
  on this return path", on the ensures (reported at the Node case).
*/

// BEGIN SPEC
lemma {:induction false} SizeMirror<T>(t: Tree<T>)
  ensures Size(Mirror(t)) == Size(t)
// END SPEC
{
  match t
  case Leaf =>
  case Node(l, _, r) => SizeMirror(l); SizeMirror(r);
}

/* SKELETON · InorderMirror
  1. A helper lemma about sequences first, outside the spec regions, with {:induction false}
     as W2 has: reversing a + b gives the reverse of b followed by the reverse of a (the
     statement is H3). Induction on a, the argument RevSeq peels (W2's shape):             R3, W2
       a empty:     the R2 step for a + b == b;                                             R2
       a nonempty:  the R2 step for the tail (a + b)[1..], then the helper on a[1..].       R2, R3
  2. InorderMirror by structural induction: `match t`; Leaf needs nothing.                 R1
  3. Node(l, x, r): the hypothesis on each subtree, then split RevSeq of
     Inorder(l) + [x] + Inorder(r) with the helper twice. + groups to the left, so that is
     (Inorder(l) + [x]) + Inorder(r): split at Inorder(r) first, then inside the first part
     (as W3 splits Post(a) + Post(b) + [k]). The other grouping, Inorder(l) + ([x] +
     Inorder(r)), fails unless you first assert that the two groupings are equal.
     RevSeq([x]) unfolds by itself.                                                         R1, W3
  Checkpoints. In the helper, without the step for a + b == b: one error, "a postcondition
  could not be proved on this return path", on the helper's ensures, at the empty branch;
  without the tail step: the same error at the nonempty branch; without the recursive call on
  a[1..]: the same error at the nonempty branch. (A helper without {:induction false} verifies
  without that call: automatic induction supplies it, but not the two asserts.) In
  InorderMirror, without any one of the two recursive calls or the two helper calls: one error,
  the postcondition, at the Node case.
*/

// BEGIN SPEC
lemma {:induction false} InorderMirror<T>(t: Tree<T>)
  ensures Inorder(Mirror(t)) == RevSeq(Inorder(t))
// END SPEC
{
  match t
  case Leaf =>
  case Node(l, x, r) =>
    InorderMirror(l);
    InorderMirror(r);
    RevConcat(Inorder(l) + [x], Inorder(r));
    RevConcat(Inorder(l), [x]);
}

lemma {:induction false} RevConcat<T>(a: seq<T>, b: seq<T>)
  ensures RevSeq(a + b) == RevSeq(b) + RevSeq(a)
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[1..] == a[1..] + b;
    RevConcat(a[1..], b);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Mirror is a match with one case per constructor, each case the result its ensures names:
    swap the children and recurse (R1).
    MirrorMirror and SizeMirror are R1's shape: match t, then the lemma on each subtree (W1).
H2. InorderMirror needs a helper about RevSeq of a concatenation, proved by induction on the
    first sequence with the two R2 steps (W2's shape). The Node case then uses the hypotheses on
    l and r and the helper twice, as W3 does for Post (R1, W3).
H3. lemma {:induction false} RevConcat<T>(a: seq<T>, b: seq<T>)
      ensures RevSeq(a + b) == RevSeq(b) + RevSeq(a)
    Node case: InorderMirror(l); InorderMirror(r); RevConcat(Inorder(l) + [x], Inorder(r));
    RevConcat(Inorder(l), [x]);
*/
