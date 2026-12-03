// H024 | Binomial heap | 60-90 min | nested datatype through seq, rank invariant, carry propagation, decreases, mutually recursive lemmas, milestones
// GOAL
//   A binomial tree BNode(rank, root, kids) holds a key root and a sequence kids of subtrees.
//   Valid(t) says t is a binomial tree of rank r = t.rank: it has exactly r kids, kid i (counting
//   from 0) has rank r - 1 - i (so the kids' ranks are r - 1, ..., 1, 0), every kid is Valid, and
//   root <= each kid's root (heap order). A binomial heap h is a sequence of Valid trees whose
//   ranks strictly increase (ValidHeap). Elems(t) is the multiset of t's keys and ElemsAll(ts) that
//   of a sequence of trees, so a heap's keys are ElemsAll(h). Size(t) counts t's nodes and
//   Pow2(n) = 2^n. Implement Insert(h, x) and Merge(h1, h2), each returning a ValidHeap whose
//   keys are exactly those of its inputs (with x added for Insert), and FindMin(h), which for a
//   nonempty ValidHeap h returns one of its keys that is <= every key of h. Prove SizeOfRank: a
//   Valid tree of rank r has 2^r nodes. The ranks of a heap behave like the 1-bits of a binary
//   number: two trees of equal rank r link into one tree of rank r + 1, as a carry. Running time
//   is not checked. The milestones RootIsMinAll and SizeOfRankAll are the partners of RootIsMin
//   and SizeOfRank: as in M035, a partner states the same fact for a sequence of trees and takes
//   one extra parameter. Both carry {:induction false}, which stops Dafny from proving them by an
//   induction of its own, so you write their recursive calls.
//
// GUIDE
//   Entries R1–R7 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each spec region below with a hole has a SKELETON: the order in which those entries are used.

/* SKELETON · Insert
  1. The milestone Link(a, b), for two Valid trees of the same rank r: the tree with the smaller
     root keeps its root, and the other tree becomes its FIRST kid, so that the kids' ranks read
     r, r - 1, ..., 0 under the new rank r + 1. Valid and Elems of `[b] + a.kids` then follow
     by themselves; with the new kid at the back, `a.kids + [b]`, neither does.                 R1
  2. The milestone InsTree(t, h), for a heap whose ranks are all >= t.rank: an empty heap gives
     [t]; a smaller rank goes in front, [t] + h, whose ranks and keys follow by themselves;
     equal ranks link t with h[0] and carry the link into h[1..]. That call's first argument
     Link(t, h[0]) is not smaller than t, so add `decreases h` below InsTree's ensures.     R1, R2
  3. InsTree's last ensures (the result is nonempty and its first rank, the smallest, is
     >= t.rank) is not needed by InsTree itself: Merge needs it (next SKELETON).                R3
  4. Insert: add the one-node tree BNode(0, x, []) with InsTree. Its keys reach this proof only
     through InsTree's ensures, where ElemsAll([]) is one unfolding too deep: first in the
     body, assert that it is the empty multiset.                                                R4
  Checkpoints. Without `decreases h`: "cannot prove termination; try supplying a decreases
  clause", at InsTree's recursive call. Without the R4 assert: "a postcondition could not be
  proved on this return path", on `ensures ElemsAll(Insert(h, x)) == ElemsAll(h) + multiset{x}`.
  Link with the new kid at the back, a.kids + [b]: that message twice at that branch, once on
  Link's Valid ensures (related location: the `forall i` of Valid) and once on its Elems
  ensures. A Link that always keeps a's root: the Valid error only.
*/

// BEGIN SPEC
datatype BTree = BNode(rank: nat, root: int, kids: seq<BTree>)

type Heap = seq<BTree>

ghost predicate Valid(t: BTree)
{
  |t.kids| == t.rank &&
  forall i :: 0 <= i < |t.kids| ==>
    t.kids[i].rank == t.rank - 1 - i && t.root <= t.kids[i].root && Valid(t.kids[i])
}

ghost predicate ValidHeap(h: Heap)
{
  (forall i :: 0 <= i < |h| ==> Valid(h[i])) &&
  (forall i, j :: 0 <= i < j < |h| ==> h[i].rank < h[j].rank)
}

ghost function Elems(t: BTree): multiset<int>
{
  multiset{t.root} + ElemsAll(t.kids)
}

ghost function ElemsAll(ts: seq<BTree>): multiset<int>
{
  if |ts| == 0 then multiset{} else Elems(ts[0]) + ElemsAll(ts[1..])
}

function Insert(h: Heap, x: int): Heap
  requires ValidHeap(h)
  ensures ValidHeap(Insert(h, x))
  ensures ElemsAll(Insert(h, x)) == ElemsAll(h) + multiset{x}
// END SPEC
{
  // WHY: Elems(BNode(0, x, [])) reaches this proof only through InsTree's ensures, and the
  // ElemsAll([]) inside it is one unfolding too deep: mention it.
  assert ElemsAll([]) == multiset{};
  InsTree(BNode(0, x, []), h)
}

// MILESTONE (optional: change or delete)
// Link two trees of the same rank r into one tree of rank r + 1.
function Link(a: BTree, b: BTree): BTree
  requires Valid(a) && Valid(b) && a.rank == b.rank
  ensures Valid(Link(a, b)) && Link(a, b).rank == a.rank + 1
  ensures Elems(Link(a, b)) == Elems(a) + Elems(b)
{
  if a.root <= b.root then BNode(a.rank + 1, a.root, [b] + a.kids)
  else BNode(b.rank + 1, b.root, [a] + b.kids)
}

// MILESTONE (optional: change or delete)
// Add a tree t to a heap h whose ranks are all >= t.rank (binary increment with carries).
function InsTree(t: BTree, h: Heap): Heap
  requires Valid(t) && ValidHeap(h)
  requires |h| == 0 || t.rank <= h[0].rank
  ensures ValidHeap(InsTree(t, h))
  ensures ElemsAll(InsTree(t, h)) == Elems(t) + ElemsAll(h)
  ensures |InsTree(t, h)| > 0 && t.rank <= InsTree(t, h)[0].rank
  // WHY: the carry's first argument Link(t, h[0]) is not smaller than t, so the default measure
  // (t, h) fails; h shrinks on every call.
  decreases h
{
  if |h| == 0 then [t]
  else if t.rank < h[0].rank then [t] + h
  else InsTree(Link(t, h[0]), h[1..])
}

/* SKELETON · Merge
  1. One heap empty: the answer is the other one.
  2. Both nonempty, different first ranks: the tree with the smaller rank goes in front of the
     merge of the rest, [h1[0]] + Merge(h1[1..], h2), or the same with h2's first tree.
     ElemsAll of that unfolds to the front tree and the merged rest by itself.              R1, W1
  3. Equal first ranks: link the two first trees (a carry) and add the link to the merge of the
     two rests with InsTree. InsTree's requires asks that the merged rest start at rank
     h1[0].rank + 1 or above. Both rests start above h1[0].rank, and InsTree's lower bound
     (R3) at the inner merge's carries keeps the merged rest's first rank above it too.     R3, W1
  4. Step 2 also needs the merged rest's first rank above the tree put in front. Here the
     verifier finds it by itself, unfolding the recursive call one level (measured: it does so
     because of Merge's Elems ensures; with ValidHeap as the only ensures the same body fails
     there). W1's function has no such ensures and needs an assert for it. If your variant
     reports ValidHeap at a branch that puts a tree in front, name the merged rest m and write
     `assert |m| == 0 || h1[0].rank < m[0].rank;` (h2[0] in the other branch), as W1 does.      W1
  Checkpoints. Without InsTree's lower-bound ensures: two errors. "a postcondition could not be
  proved on this return path" at the branch that puts h1[0] in front, on
  `ensures ValidHeap(Merge(h1, h2))`, related location the rank order `forall i, j` of
  ValidHeap; and "function precondition could not be proved" at the InsTree call, related
  location `requires |h| == 0 || t.rank <= h[0].rank`.
*/

// BEGIN SPEC
function Merge(h1: Heap, h2: Heap): Heap
  requires ValidHeap(h1) && ValidHeap(h2)
  ensures ValidHeap(Merge(h1, h2))
  ensures ElemsAll(Merge(h1, h2)) == ElemsAll(h1) + ElemsAll(h2)
// END SPEC
{
  if |h1| == 0 then h2
  else if |h2| == 0 then h1
  else if h1[0].rank < h2[0].rank then [h1[0]] + Merge(h1[1..], h2)
  else if h2[0].rank < h1[0].rank then [h2[0]] + Merge(h1, h2[1..])
  else InsTree(Link(h1[0], h2[0]), Merge(h1[1..], h2[1..]))
}

/* SKELETON · FindMin
  1. One tree: its root. More: the smaller of h[0].root and FindMin(h[1..]), compared as W2
     compares two tops.                                                                         W2
  2. A root is below every key of its own tree: the milestone RootIsMin, called first in the
     body, `RootIsMin(h[0]);` followed by the result expression.                            R6, W2
  3. RootIsMin and its partner RootIsMinAll(ts, r), which has {:induction false}: every key of
     ts is >= r when every tree of ts is Valid with root >= r. RootIsMin calls the partner on
     (t.kids, t.root); Valid(t) gives its requires. The partner, ts nonempty: RootIsMin on
     ts[0] and the partner on (ts[1..], r). ElemsAll(ts) unfolds to its first tree and the rest
     by itself.                                                                                 R5
  Checkpoints. Without the RootIsMin call in FindMin: "a postcondition could not be proved on
  this return path", on `ensures forall y :: y in ElemsAll(h) ==> FindMin(h) <= y`. Without the
  call in RootIsMin: the same message on RootIsMin's ensures, at the body's opening brace. In the
  partner, without either call: the same message on the partner's ensures, at the nonempty
  branch `if |ts| > 0 {`. Without {:induction false} on the partner it verifies without the call
  on ts[1..], but not without the call on ts[0], nor with an empty body.
*/

// BEGIN SPEC
function FindMin(h: Heap): int
  requires ValidHeap(h) && |h| > 0
  ensures FindMin(h) in ElemsAll(h)
  ensures forall y :: y in ElemsAll(h) ==> FindMin(h) <= y
// END SPEC
{
  RootIsMin(h[0]);
  if |h| == 1 then h[0].root
  else
    var m := FindMin(h[1..]);
    if h[0].root <= m then h[0].root else m
}

// MILESTONE (optional: change or delete)
lemma RootIsMin(t: BTree)
  requires Valid(t)
  ensures forall y :: y in Elems(t) ==> t.root <= y
{
  RootIsMinAll(t.kids, t.root);
}

// MILESTONE (optional: change or delete)
lemma {:induction false} RootIsMinAll(ts: seq<BTree>, r: int)
  requires forall i :: 0 <= i < |ts| ==> Valid(ts[i]) && r <= ts[i].root
  ensures forall y :: y in ElemsAll(ts) ==> r <= y
{
  if |ts| > 0 {
    RootIsMin(ts[0]);
    RootIsMinAll(ts[1..], r);
  }
}

/* SKELETON · SizeOfRank
  1. The milestone SizeOfRankAll(ts, r), which has {:induction false}: kids of ranks r - 1, ...,
     1, 0, each Valid, have SizeAll(ts) == Pow2(r) - 1 nodes together (1 + 2 + ... + 2^(r-1)).
     It is SizeOfRank's partner, with the rank r as its extra parameter.                    R5, R7
  2. SizeOfRank: Size(t) unfolds to 1 + SizeAll(t.kids) by itself; call the partner on
     (t.kids, t.rank). Valid(t) gives its requires.                                             R5
  3. The partner, ts nonempty: SizeOfRank on ts[0] (rank r - 1, so Pow2(r - 1) nodes) and the
     partner on (ts[1..], r - 1). The requires at ts[1..] holds by itself (the index shift of
     R7), and Pow2(r - 1) + Pow2(r - 1) - 1 == Pow2(r) - 1 needs no step.                   R5, R7
  4. No decreases clauses: ts[0] and ts[1..] are smaller than ts, and t.kids is smaller than t.
  Checkpoints. Without the partner call in SizeOfRank: "a postcondition could not be proved on
  this return path", on `ensures Size(t) == Pow2(t.rank)`, at the body's opening brace. In the
  partner, without either call: the same message on its ensures, at `if |ts| > 0 {`. A call on
  a tree built anew, SizeOfRank(BNode(r, 0, ts)): "cannot prove termination; try supplying a
  decreases clause". Without {:induction false} on the partner, its body can be empty: Dafny's
  own induction supplies both calls.
*/

// BEGIN SPEC
ghost function Size(t: BTree): nat
{
  1 + SizeAll(t.kids)
}

ghost function SizeAll(ts: seq<BTree>): nat
{
  if |ts| == 0 then 0 else Size(ts[0]) + SizeAll(ts[1..])
}

ghost function Pow2(n: nat): nat
{
  if n == 0 then 1 else 2 * Pow2(n - 1)
}

lemma SizeOfRank(t: BTree)
  requires Valid(t)
  ensures Size(t) == Pow2(t.rank)
// END SPEC
{
  SizeOfRankAll(t.kids, t.rank);
}

// MILESTONE (optional: change or delete)
// The kids of a Valid tree of rank r: ranks r - 1, ..., 1, 0, each Valid.
lemma {:induction false} SizeOfRankAll(ts: seq<BTree>, r: nat)
  requires |ts| == r
  requires forall i :: 0 <= i < |ts| ==> ts[i].rank == r - 1 - i && Valid(ts[i])
  ensures SizeAll(ts) == Pow2(r) - 1
{
  if |ts| > 0 {
    SizeOfRank(ts[0]);
    SizeOfRankAll(ts[1..], r - 1);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The ranks work like binary addition. Link is the carry (R1), InsTree adds one tree and
    propagates carries (R2 for its measure), Merge adds two heaps (W1's walk, plus carries).
    FindMin and SizeOfRank need a lemma pair over the kids each (R5), as in M035.
H2. InsTree needs `decreases h` and an ensures that its result's first rank is >= t.rank (R3);
    Merge relies on that bound in two branches. Insert needs one R4 assert. FindMin calls
    RootIsMin(h[0]) in its body (R6, W2). Each partner lemma takes one extra parameter: the
    bound r for RootIsMinAll, the rank r for SizeOfRankAll (R7).
H3. Link: if a.root <= b.root then BNode(a.rank + 1, a.root, [b] + a.kids)
          else BNode(b.rank + 1, b.root, [a] + b.kids)
    InsTree: if |h| == 0 then [t] else if t.rank < h[0].rank then [t] + h
             else InsTree(Link(t, h[0]), h[1..])
    Merge, equal first ranks: InsTree(Link(h1[0], h2[0]), Merge(h1[1..], h2[1..]))
    Partners, ts nonempty: RootIsMin(ts[0]); RootIsMinAll(ts[1..], r);
                           SizeOfRank(ts[0]); SizeOfRankAll(ts[1..], r - 1);
*/
