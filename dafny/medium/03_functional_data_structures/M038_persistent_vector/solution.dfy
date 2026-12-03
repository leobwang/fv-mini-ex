// M038 | Persistent vector on a perfect tree | 10-15 min | datatype, seq model, perfect tree, index arithmetic, lemma call in a function body, seq update
// GOAL
//   A PTree stores a vector in its leaves: Leaf(v) holds one value, Node(l, r) the values of l
//   followed by those of r. ToSeq(t) is that vector, the leaf values left to right. Perfect(t, d)
//   says every leaf of t is at depth d (the root is at depth 0), so t holds Pow2(d) = 2^d values,
//   and when t is a Node(l, r), l and r are perfect of depth d - 1 and l holds the first
//   Pow2(d - 1) of them. Write Get(t, d, i), the value at index i, and Set(t, d, i, x), a perfect
//   tree of depth d for the vector with index i replaced by x. ToSeq is ghost, so code may not
//   compute |ToSeq(l)|: split at Pow2(d - 1), and let the verifier know why that is the same
//   number. The natural Set rebuilds the nodes on the path to index i and keeps every other
//   subtree (path copying), but the spec does not and cannot ask for that: datatypes are values,
//   so a kept subtree and a fresh copy of it are equal.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Get
  1. A length lemma first, outside the spec regions: a perfect tree of depth d holds Pow2(d)
     values, |ToSeq(t)| == Pow2(d) under the requires Perfect(t, d). Its body may stay empty:
     Dafny's automatic induction makes the calls on both children by itself (R1's probe).     R1
  2. Get: match on t. A Leaf(v) holds one value, so i is 0 and the answer is v; the index
     fact [v][0] == v needs no step.                                                          R3
  3. A Node(l, r): unfolding Perfect gives d > 0 by itself, so d - 1 is a nat. Call the length
     lemma on l at depth d - 1 inside the body, before the split (R2's shape). Then compare i
     with Pow2(d - 1): recurse into l at i, or into r at i - Pow2(d - 1).                     R2
  4. Nothing else: ToSeq(t) unfolds by itself to ToSeq(l) + ToSeq(r), and the index of a
     concatenation, on either side, needs no step.                                            R3
  Checkpoints. Without the lemma call: three errors, "function precondition could not be
  proved" at each of the two recursive calls (related location i < |ToSeq(t)| in the
  requires), and "a postcondition could not be proved on this return path" at the call into r.
  Splitting at Pow2(d) instead of Pow2(d - 1): the precondition error at the call into l and
  the postcondition error at the call into r. A length lemma with {:induction false} and an
  empty body: "a postcondition could not be proved on this return path" at the lemma body's
  opening brace; with the call on l only, the same error at its Node case.
*/

// BEGIN SPEC
datatype PTree = Leaf(v: int) | Node(l: PTree, r: PTree)

function Pow2(n: nat): nat
{
  if n == 0 then 1 else 2 * Pow2(n - 1)
}

ghost predicate Perfect(t: PTree, d: nat)
{
  match t
  case Leaf(_) => d == 0
  case Node(l, r) => d > 0 && Perfect(l, d - 1) && Perfect(r, d - 1)
}

ghost function ToSeq(t: PTree): seq<int>
{
  match t
  case Leaf(v) => [v]
  case Node(l, r) => ToSeq(l) + ToSeq(r)
}

function Get(t: PTree, d: nat, i: nat): int
  requires Perfect(t, d) && i < |ToSeq(t)|
  ensures Get(t, d, i) == ToSeq(t)[i]
// END SPEC
{
  match t
  case Leaf(v) => v
  case Node(l, r) =>
    // WHY: code splits at Pow2(d - 1); the calls' preconditions need that to be |ToSeq(l)|.
    LenOk(l, d - 1);
    if i < Pow2(d - 1) then Get(l, d - 1, i) else Get(r, d - 1, i - Pow2(d - 1))
}

// WHY: an empty body is enough: Dafny's automatic induction calls LenOk on l and r by itself.
lemma LenOk(t: PTree, d: nat)
  requires Perfect(t, d)
  ensures |ToSeq(t)| == Pow2(d)
{
}

/* SKELETON · Set
  1. The same walk as Get: match on t, and a Leaf becomes Leaf(x).                            R3
  2. A Node(l, r): call the length lemma on l at depth d - 1 before the split, as in Get.
     Then rebuild only the side index i lies in, Node(Set(l, d - 1, i, x), r) or
     Node(l, Set(r, d - 1, i - Pow2(d - 1), x)), and keep the other child as it is.      R2, W1
  3. Both ensures then hold by themselves. The recursive call's own ensures give Perfect
     and ToSeq of the rebuilt child; ToSeq of the new Node unfolds by itself to the
     concatenation of its children's sequences, and updating index i of ToSeq(l) + ToSeq(r)
     splits into an update of one side with no step.                                          R3
  Checkpoints. Without the lemma call: three errors, "function precondition could not be
  proved" at Set(l, …) and at Set(r, …) (related location i < |ToSeq(t)| in the requires),
  and "a postcondition could not be proved on this return path" at the Node(l, Set(r, …))
  branch, on the ToSeq ensures. Returning Leaf(v) for a Leaf(v), ignoring x: the same
  postcondition error, at that Leaf case.
*/

// BEGIN SPEC
function Set(t: PTree, d: nat, i: nat, x: int): PTree
  requires Perfect(t, d) && i < |ToSeq(t)|
  ensures Perfect(Set(t, d, i, x), d)
  ensures ToSeq(Set(t, d, i, x)) == ToSeq(t)[i := x]
// END SPEC
{
  match t
  case Leaf(_) => Leaf(x)
  case Node(l, r) =>
    LenOk(l, d - 1);
    if i < Pow2(d - 1) then Node(Set(l, d - 1, i, x), r)
    else Node(l, Set(r, d - 1, i - Pow2(d - 1), x))
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Code cannot ask how many values l holds (ToSeq is ghost), but it knows the depth: a perfect
    left child of depth d - 1 holds Pow2(d - 1) of them. The verifier does not know that until
    a lemma says so (R1) and the body calls it (R2).
H2. Prove |ToSeq(t)| == Pow2(d) for a perfect t of depth d; automatic induction proves it. In
    both Get and Set, call it on l at depth d - 1 before comparing i with Pow2(d - 1). Set
    rebuilds only the side it enters and keeps the other child (W1).
H3. lemma LenOk(t: PTree, d: nat) requires Perfect(t, d) ensures |ToSeq(t)| == Pow2(d) { }
    Get's Node case:
      case Node(l, r) =>
        LenOk(l, d - 1);
        if i < Pow2(d - 1) then Get(l, d - 1, i) else Get(r, d - 1, i - Pow2(d - 1))
*/
