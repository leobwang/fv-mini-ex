// M040 | Braun tree as a flexible array | 20 min | Braun tree, interleaving seq model, index lemma by parity, lemma calls in function bodies, decreases on swapped arguments
// GOAL
//   A Braun tree stores a sequence in a binary tree. Node(l, x, r) holds the first element x; its
//   left subtree l holds the elements at positions 1, 3, 5, … and its right subtree r those at
//   positions 2, 4, 6, …. Interleave(a, b) is a[0], b[0], a[1], b[1], …, with the rest of the
//   longer one at the end, and ToSeq(t) is the sequence t stands for. Size(t) counts the nodes, and
//   Braun(t) says that at every node Size(r) <= Size(l) <= Size(r) + 1. Write Cons(x, t), which
//   puts x in front and keeps the shape. Get(t, i) is given: it walks one path to position i
//   (index 0 is the root, odd i goes left to (i - 1) / 2, even i > 0 goes right to i / 2 - 1, and
//   a Leaf gives 0). Prove GetOk: on a Braun tree, for i < |ToSeq(t)|, Get(t, i) is ToSeq(t)[i].
//   ToSeq and Interleave are ghost; only Cons and Get run. Cons carries `decreases t` because its
//   recursive call changes x, the first parameter of Dafny's default measure.
//
// GUIDE
//   Entries R1–R3 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each item below has a SKELETON: the order in which those entries are used.

/* SKELETON · Cons
  1. Two lemmas first, outside the spec regions, each with {:induction false}:
       the length of an interleaving, |Interleave(a, b)| == |a| + |b|. Induction with the
       call on (b, a[1..]): the arguments swap, as in Interleave's own call, so the lemma
       needs Interleave's clause, decreases |a| + |b|.                                       R1
       the length of the model, |ToSeq(t)| == Size(t): an ordinary tree induction. Match
       on t; in the Node(l, _, r) case call it on l and on r, and the first lemma on
       ToSeq(l), ToSeq(r).
  2. Cons, the Leaf case: the one-node tree Node(Leaf, x, Leaf). Nothing to prove.
  3. Cons, the Node(l, y, r) case: y moves down. The new tree is Node(Cons(y, r), x, l): the
     old right subtree with y in front becomes the left one, the old left one the right one.
  4. The sequence needs no step. The recursive call's ensures,
     ToSeq(Cons(y, r)) == [y] + ToSeq(r), is known by itself, and ToSeq of the new node
     unfolds by itself through Interleave([y] + ToSeq(r), ToSeq(l)) to
     [x] + [y] + Interleave(ToSeq(l), ToSeq(r)), which is [x] + ToSeq(t). No assert.          R2
  5. The shape needs Size(Cons(y, r)) == Size(r) + 1, which is not known. Call the model's
     length lemma on Cons(y, r) and on r, before the node expression (`L(x); e`).            R2
  Checkpoints. Without either call of step 5: two errors, "a postcondition could not be
  proved on this return path", on Cons's ensures at the node expression, with related
  location `Size(r) <= Size(l) <= Size(r) + 1` in Braun. In the Interleave lemma, without
  its decreases clause: "cannot prove termination; try supplying a decreases clause" at the
  call. In the model's lemma, without any one of its three calls: "a postcondition could not
  be proved on this return path" on its ensures, at the Node case. Without
  {:induction false}, the Interleave lemma verifies with an empty body (with the decreases
  clause only), and the model's lemma verifies with only the call on ToSeq(l), ToSeq(r).
*/

// BEGIN SPEC
datatype Tree = Leaf | Node(left: Tree, key: int, right: Tree)

ghost function Size(t: Tree): nat
{
  match t
  case Leaf => 0
  case Node(l, _, r) => Size(l) + 1 + Size(r)
}

ghost predicate Braun(t: Tree)
{
  match t
  case Leaf => true
  case Node(l, _, r) => Size(r) <= Size(l) <= Size(r) + 1 && Braun(l) && Braun(r)
}

ghost function Interleave(a: seq<int>, b: seq<int>): seq<int>
  decreases |a| + |b|
{
  if |a| == 0 then b else [a[0]] + Interleave(b, a[1..])
}

ghost function ToSeq(t: Tree): seq<int>
{
  match t
  case Leaf => []
  case Node(l, x, r) => [x] + Interleave(ToSeq(l), ToSeq(r))
}

function Cons(x: int, t: Tree): Tree
  requires Braun(t)
  ensures Braun(Cons(x, t)) && ToSeq(Cons(x, t)) == [x] + ToSeq(t)
  decreases t
// END SPEC
{
  match t
  case Leaf => Node(Leaf, x, Leaf)
  case Node(l, y, r) =>
    // WHY: Braun needs Size(Cons(y, r)) == Size(r) + 1; the ensures gives only the sequence.
    ToSeqLen(Cons(y, r)); ToSeqLen(r);
    Node(Cons(y, r), x, l)
}

// WHY: Interleave's call swaps its arguments, so the default measure (a, b) does not go down.
lemma {:induction false} InterleaveLen(a: seq<int>, b: seq<int>)
  ensures |Interleave(a, b)| == |a| + |b|
  decreases |a| + |b|
{
  if |a| > 0 { InterleaveLen(b, a[1..]); }
}

lemma {:induction false} ToSeqLen(t: Tree)
  ensures |ToSeq(t)| == Size(t)
{
  match t
  case Leaf =>
  case Node(l, _, r) =>
    ToSeqLen(l); ToSeqLen(r); InterleaveLen(ToSeq(l), ToSeq(r));
}

/* SKELETON · GetOk
  1. An index lemma, outside the spec regions, with {:induction false}: for
     |b| <= |a| <= |b| + 1 and k < |a| + |b|, the element of Interleave(a, b) at k is a[k / 2]
     for even k and b[k / 2] for odd k. Its FIRST ensures is the length,
     |Interleave(a, b)| == |a| + |b|: the second one indexes Interleave(a, b).              R3
  2. Its proof: the Interleave length lemma for the first ensures. For k > 0, the element at k
     of [a[0]] + Interleave(b, a[1..]) is the element at k - 1 of Interleave(b, a[1..]) by
     itself; call the index lemma on (b, a[1..], k - 1). The arguments swap and the parity
     flips, so the two cancel. The swap also needs a decreases clause: decreases k, or
     decreases |a| + |b| (both verify).                                               R1, R3, W1
  3. GetOk: match t with one case, Node(l, x, r). The requires i < |ToSeq(t)| rules out Leaf
     (ToSeq(Leaf) is empty), and the verifier proves the match complete.
  4. First the lengths: the model's length lemma on l and on r turns Braun's size condition
     into |ToSeq(r)| <= |ToSeq(l)| <= |ToSeq(r)| + 1, and the Interleave length lemma on
     ToSeq(l), ToSeq(r) gives |ToSeq(t)| == 1 + |ToSeq(l)| + |ToSeq(r)|. They also give the
     requires of the calls below.                                                            R2
  5. i == 0 needs nothing: Get returns x, and ToSeq(t)[0] is x by itself. For i > 0, call the
     index lemma at ToSeq(l), ToSeq(r), i - 1; then GetOk on Get's own recursive call: on
     (l, (i - 1) / 2) for odd i, on (r, i / 2 - 1) for even i.                               R2
  Checkpoints. Without the index lemma's call: one error, "a postcondition could not be proved
  on this return path" on GetOk's ensures, at the opening brace of the odd branch. Without the
  model's length lemma on l, or on r: two errors, "a precondition for this call could not be
  proved", at the index lemma's call, with related location its balance condition
  `|b| <= |a| <= |b| + 1`. Without the Interleave length call: one such error, related location
  `k < |a| + |b|`. With no lemma call but GetOk's own two: three errors, the postcondition one
  at the odd branch and "a precondition for this call could not be proved" at both GetOk calls,
  related location `i < |ToSeq(t)|`. Without GetOk's own two calls: it still verifies, because
  automatic induction supplies them (GetOk has no {:induction false}: its empty body fails
  anyway). In the index lemma: without its length ensures, "index out of range" on the element
  ensures; without the length call, the postcondition error on the length ensures; without the
  call on (b, a[1..], k - 1), the postcondition error on the element ensures; without the
  decreases clause, "cannot prove termination" at the call.
*/

// BEGIN SPEC
function Get(t: Tree, i: nat): int
{
  match t
  case Leaf => 0
  case Node(l, x, r) =>
    if i == 0 then x
    else if i % 2 == 1 then Get(l, (i - 1) / 2)
    else Get(r, i / 2 - 1)
}

lemma GetOk(t: Tree, i: nat)
  requires Braun(t) && i < |ToSeq(t)|
  ensures Get(t, i) == ToSeq(t)[i]
// END SPEC
{
  match t
  case Node(l, x, r) =>
    // WHY: InterleaveAt's requires are about the lengths of ToSeq(l) and ToSeq(r); Braun speaks of Size.
    ToSeqLen(l); ToSeqLen(r); InterleaveLen(ToSeq(l), ToSeq(r));
    if i > 0 {
      InterleaveAt(ToSeq(l), ToSeq(r), i - 1);
      if i % 2 == 1 { GetOk(l, (i - 1) / 2); } else { GetOk(r, i / 2 - 1); }
    }
}

// WHY: the second ensures indexes Interleave(a, b), so the length ensures must come first.
lemma {:induction false} InterleaveAt(a: seq<int>, b: seq<int>, k: nat)
  requires |b| <= |a| <= |b| + 1 && k < |a| + |b|
  ensures |Interleave(a, b)| == |a| + |b|
  ensures Interleave(a, b)[k] == if k % 2 == 0 then a[k / 2] else b[k / 2]
  decreases k
{
  InterleaveLen(a, b);
  if k > 0 { InterleaveAt(b, a[1..], k - 1); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Braun is about Size and the contracts are about ToSeq, so both functions need a lemma that
    links the two, |ToSeq(t)| == Size(t), and that lemma needs the length of an interleaving.
    GetOk also needs the element of an interleaving at a position (R3, W1).
H2. Interleave's call swaps its arguments, so every lemma that follows it needs a decreases
    clause (R1). Cons: call the model's length lemma on Cons(y, r) and r (R2). GetOk: the length
    lemmas on l and r, the Interleave length lemma, then for i > 0 the index lemma at i - 1 and
    GetOk at Get's recursive call (R2, R3, W1).
H3. lemma {:induction false} InterleaveLen(a: seq<int>, b: seq<int>)
      ensures |Interleave(a, b)| == |a| + |b|
      decreases |a| + |b|
    lemma {:induction false} ToSeqLen(t: Tree)
      ensures |ToSeq(t)| == Size(t)
    lemma {:induction false} InterleaveAt(a: seq<int>, b: seq<int>, k: nat)
      requires |b| <= |a| <= |b| + 1 && k < |a| + |b|
      ensures |Interleave(a, b)| == |a| + |b|
      ensures Interleave(a, b)[k] == if k % 2 == 0 then a[k / 2] else b[k / 2]
      decreases k
    Cons, Node(l, y, r): ToSeqLen(Cons(y, r)); ToSeqLen(r); Node(Cons(y, r), x, l)
    GetOk, Node(l, x, r): ToSeqLen(l); ToSeqLen(r); InterleaveLen(ToSeq(l), ToSeq(r)); then, for
      i > 0, InterleaveAt(ToSeq(l), ToSeq(r), i - 1) and GetOk(l, (i - 1) / 2) for odd i,
      GetOk(r, i / 2 - 1) for even i
*/
