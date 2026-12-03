// E082 | Linear-time in-order flatten | 2-3 min | accumulator generalization, helper lemma, binary tree
// GOAL
//   Tree is a binary tree: Leaf, or Node(left, key, right). Inorder(t) lists its keys in order
//   (left subtree, key, right subtree); it is the spec, a ghost function. InorderAcc(t, acc) walks
//   t from the right, putting each key in front of the list acc built so far, so it never
//   concatenates two long lists; Flatten(t) = InorderAcc(t, []). Prove FlattenOk. An induction on
//   t alone gets stuck, even Dafny's own: state a lemma about InorderAcc(t, acc) for EVERY acc.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · FlattenOk
  1. Why the direct induction sticks: in case Node(l, k, r), Flatten(t) unfolds to
     InorderAcc(l, [k] + InorderAcc(r, [])). The recursion on l runs with an accumulator
     that is not [], so a hypothesis about Flatten(l) = InorderAcc(l, []) never applies.     R1
  2. After FlattenOk's body (outside the spec region), state a helper lemma with two
     parameters, a tree t and an accumulator acc: InorderAcc(t, acc) equals the in-order
     list of t followed by acc.                                                             R1
  3. Its body may stay empty: Dafny's automatic induction proves it, since its hypothesis
     now holds for every acc. To write the induction yourself (with {:induction false}):
     `match t`, and one call per subtree, each with the accumulator InorderAcc passes to it. R1, W1
  4. FlattenOk's body: one call of the helper, at the accumulator Flatten starts with.        R2
  Checkpoints. Without the call of step 4 (an empty body): one error, "a postcondition could
  not be proved on this return path", at FlattenOk's opening brace, with its ensures as related
  location. A helper stated only for acc = [] (`ensures InorderAcc(t, []) == Inorder(t)`):
  FlattenOk verifies, but the same error moves to the helper's opening brace. Writing the
  induction yourself with only one of the two calls, or with acc for the left subtree's
  accumulator: the same error at the helper's `case Node(l, k, r)`.
*/

// BEGIN SPEC
datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)

ghost function Inorder(t: Tree): seq<int>
{
  match t
  case Leaf => []
  case Node(l, k, r) => Inorder(l) + [k] + Inorder(r)
}

function InorderAcc(t: Tree, acc: seq<int>): seq<int>
{
  match t
  case Leaf => acc
  case Node(l, k, r) => InorderAcc(l, [k] + InorderAcc(r, acc))
}

function Flatten(t: Tree): seq<int>
{
  InorderAcc(t, [])
}

lemma FlattenOk(t: Tree)
  ensures Flatten(t) == Inorder(t)
// END SPEC
{
  InorderAccOk(t, []);
}

// WHY: FlattenOk alone cannot be proved by induction (the accumulator changes on the way down);
// this lemma holds for every acc, so its induction hypothesis applies. Dafny's automatic
// induction proves it with an empty body.
lemma InorderAccOk(t: Tree, acc: seq<int>)
  ensures InorderAcc(t, acc) == Inorder(t) + acc
{
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Unfold Flatten(Node(l, k, r)): the call on l carries the accumulator [k] + InorderAcc(r, []),
    not [], so no fact about Flatten(l) helps (R1's R1_direct probes). Prove a fact about
    InorderAcc(t, acc) for every acc first.
H2. Helper lemma: InorderAcc(t, acc) is the in-order list of t with acc appended. Its body can
    stay empty (R1's R1_auto probe), or be W1's two calls. Then FlattenOk calls it at acc = [] (R2).
H3. lemma InorderAccOk(t: Tree, acc: seq<int>) ensures InorderAcc(t, acc) == Inorder(t) + acc { }
    and FlattenOk's body: InorderAccOk(t, []);
*/
