// H018 | Leftist heap: merge and the logarithmic right spine | 30-60 min | datatype, cached field, global heap order, multiset, smart constructor, decreases on cached ranks, structural induction, {:induction false}, Pow2 and Log2, milestones
// GOAL
//   A leftist heap is a tree E | T(rank, key, left, right) whose nodes cache their rank; Rank(h)
//   reads it (0 for E). Leftist(h), the shape invariant, checks at every node that
//   Rank(right) <= Rank(left) and that the cached rank is Rank(right) + 1, so Rank(h) is the
//   length of h's right spine (the path that always goes right until E). Elems(h) is the
//   multiset of keys, and HeapOrd(h), the heap order, says every key is <= every key below it.
//   Make(k, a, b) is E084's smart constructor, frozen here with its body. Write Merge, Insert,
//   FindMin and DeleteMin; each keeps both invariants and changes Elems as stated. Merge's
//   frozen `decreases Rank(a) + Rank(b)` accepts only recursive calls whose two ranks have a
//   smaller sum. Going down a right spine always does that; a left child does it only where its
//   rank is known to be small enough (when both children have the same rank). Then prove why the
//   shape matters. RankBound: Pow2(Rank(h)) <= Size(h) + 1, where Size(h) counts the nodes and
//   Pow2(n) = 2^n. MergeSteps: Steps(a, b), the number of recursive calls of the merge that goes
//   down the right spines (whatever your Merge does), is at most Log2(Size(a) + 1) + Log2(Size(b) +
//   1), where Log2(n) is log base 2 of n rounded down (0 for n <= 1). RankBound carries {:induction
//   false}, which stops Dafny from supplying its hypotheses for the two children by an induction of
//   its own: you write those calls. The three milestones carry it too.
//
// GUIDE
//   Entries R1–R9 (one per construct) and W1 (R8 + R9 chained), each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each spec region below with a hole has a SKELETON: the order in which those entries are used.

/* SKELETON · Merge
  1. `match (a, b)`, as in R3's merge. When either heap is E, the result is the other one.   R3
  2. Both nonempty: the smaller root (either one on a tie) is the new root, and Make rebuilds
     the node around it from two heaps; Make picks which goes right and fills in the rank, and
     its body unfolds by itself. One of those two heaps is a recursive call. About its result
     the verifier knows only Merge's own ensures at that call.                                R1
  3. What goes into the recursive call is not a free choice: the frozen decreases clause
     Rank(a) + Rank(b) accepts a call only where Leftist makes the sum smaller. Work out from
     Leftist which child always does that; the other child of the kept root stays as it is.   R2
  4. HeapOrd of the new node needs, in each branch, one fact that the verifier does not chain
     by itself. Find it by comparing the new root with the keys that reach the node from the
     other heap, and assert it before the Make. Each branch needs its own assert.             R3
  Checkpoints. A recursive call that passes a left child: "decreases clause might not
  decrease" at that call. Without the assert in the second branch: "a postcondition could not
  be proved on this return path" at that branch's Make, with two related locations: the
  ensures `HeapOrd(Merge(a, b)) && Leftist(…)`, and in HeapOrd the conjunct
  `(forall z :: z in Elems(l) ==> k <= z)`. Without the assert in the first branch:
  "Verification out of resource (Merge)" at `function Merge`: the verifier gives up instead of
  naming the gap.
*/

// BEGIN SPEC
datatype Heap = E | T(rank: nat, key: int, left: Heap, right: Heap)

function Rank(h: Heap): nat { if h.E? then 0 else h.rank }

ghost function Elems(h: Heap): multiset<int>
{
  match h
  case E => multiset{}
  case T(_, k, l, r) => multiset{k} + Elems(l) + Elems(r)
}

ghost predicate HeapOrd(h: Heap)
{
  match h
  case E => true
  case T(_, k, l, r) =>
    HeapOrd(l) && HeapOrd(r) &&
    (forall z :: z in Elems(l) ==> k <= z) &&
    (forall z :: z in Elems(r) ==> k <= z)
}

ghost predicate Leftist(h: Heap)
{
  match h
  case E => true
  case T(n, _, l, r) => Leftist(l) && Leftist(r) && Rank(r) <= Rank(l) && n == Rank(r) + 1
}

function Make(k: int, a: Heap, b: Heap): Heap
  requires Leftist(a) && Leftist(b)
  ensures Leftist(Make(k, a, b))
  ensures Make(k, a, b).T? && Make(k, a, b).key == k
  ensures Elems(Make(k, a, b)) == multiset{k} + Elems(a) + Elems(b)
{
  if Rank(b) <= Rank(a) then T(Rank(b) + 1, k, a, b)
  else T(Rank(a) + 1, k, b, a)
}

function Merge(a: Heap, b: Heap): Heap
  requires HeapOrd(a) && Leftist(a)
  requires HeapOrd(b) && Leftist(b)
  ensures HeapOrd(Merge(a, b)) && Leftist(Merge(a, b))
  ensures Elems(Merge(a, b)) == Elems(a) + Elems(b)
  decreases Rank(a) + Rank(b)
// END SPEC
{
  match (a, b)
  case (E, _) => b
  case (_, E) => a
  case (T(_, x, al, ar), T(_, y, bl, br)) =>
    // WHY: the smaller root stays on top; the rest goes down its right spine (the decreases clause).
    if x <= y then
      // WHY: x <= y and y below all of b; the verifier does not chain them inside Merge(ar, b).
      assert forall z :: z in Elems(b) ==> x <= z;
      Make(x, al, Merge(ar, b))
    else
      assert forall z :: z in Elems(a) ==> y <= z;
      Make(y, bl, Merge(a, br))
}

/* SKELETON · Insert
  1. Insert is a merge of h with a one-node heap that holds x. How you build that one-node
     heap decides whether Merge's requires are known for it at the call.                      R4
  Checkpoints. The node written out, Merge(h, T(1, x, E, E)): two errors at the Merge call.
  "function precondition could not be proved", with related locations
  `requires HeapOrd(b) && Leftist(b)` and, in HeapOrd, `(forall z :: z in Elems(r) ==> k <= z)`;
  and "a postcondition could not be proved on this return path" on
  `ensures Elems(Insert(h, x)) == Elems(h) + multiset{x}`: inside HeapOrd's quantifiers the
  facts about E are not found (R4). Merge(h, T(0, x, E, E)): the precondition error twice, the
  second with related location the Leftist line `… && n == Rank(r) + 1`.
*/

// BEGIN SPEC
function Insert(h: Heap, x: int): Heap
  requires HeapOrd(h) && Leftist(h)
  ensures HeapOrd(Insert(h, x)) && Leftist(Insert(h, x))
  ensures Elems(Insert(h, x)) == Elems(h) + multiset{x}
// END SPEC
{
  // WHY: Make's ensures carry the one-node heap's facts; T(1, x, E, E) written out does not verify.
  Merge(h, Make(x, E, E))
}

/* SKELETON · FindMin
  1. Return the key that heap order puts below every other one. Membership in the multiset and
     the lower bound need no step: membership splits through `+` by itself.                   R5
  Checkpoints. The stub 0: "a postcondition could not be proved on this return path", once on
  each ensures. A child's key, `if h.left.T? then h.left.key else h.key`: that error on the
  second ensures only, and DeleteMin's Elems ensures, which mentions FindMin(h), fails too.
*/

// BEGIN SPEC
function FindMin(h: Heap): int
  requires HeapOrd(h) && h.T?
  ensures FindMin(h) in Elems(h)
  ensures forall y :: y in Elems(h) ==> FindMin(h) <= y
// END SPEC
{
  h.key
}

/* SKELETON · DeleteMin
  1. Remove the root. What is left is its two children, both heaps: combine them with a
     function you have already written. Elems(h) minus one copy of the root's key is the
     children's Elems by itself, and FindMin(h) unfolds to the root's key.                   R5
  Checkpoints. h.right in place of the combination: "a postcondition could not be proved on
  this return path" on `ensures Elems(DeleteMin(h)) == Elems(h) - multiset{FindMin(h)}`.
*/

// BEGIN SPEC
function DeleteMin(h: Heap): Heap
  requires HeapOrd(h) && Leftist(h) && h.T?
  ensures HeapOrd(DeleteMin(h)) && Leftist(DeleteMin(h))
  ensures Elems(DeleteMin(h)) == Elems(h) - multiset{FindMin(h)}
// END SPEC
{
  Merge(h.left, h.right)
}

/* SKELETON · RankBound
  1. The milestone Pow2Mono first, by induction on the gap j - i: one recursive call that
     shrinks the gap, in the case where there is one. Keep its {:induction false}.           R6
  2. RankBound: `match h`. E: nothing to do (Pow2(0) = 1 <= 0 + 1).                           R7
  3. A node: Size(h) and Rank(h) unfold by themselves, and Leftist gives Rank(h) in terms of
     one child's rank. With {:induction false} nothing is known about the children yet: write
     the induction hypotheses as calls. They bound Pow2 at two different ranks. Write the goal
     out on paper with Rank(h) unfolded, find the one inequality between two Pow2 values that
     closes the arithmetic, and get it from a Pow2Mono call; the invariant tells you its
     arguments.                                                                              R7
  Checkpoints. Without either hypothesis call, or without the Pow2Mono call: "a postcondition
  could not be proved on this return path" on `ensures Pow2(Rank(h)) <= Size(h) + 1`, at the
  `case T(_, _, l, r) =>` line. In Pow2Mono, without its recursive call: the same error on its
  ensures, at `if i < j {`.
*/

// BEGIN SPEC
ghost function Size(h: Heap): nat
{
  match h
  case E => 0
  case T(_, _, l, r) => 1 + Size(l) + Size(r)
}

ghost function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

lemma {:induction false} RankBound(h: Heap)
  requires Leftist(h)
  ensures Pow2(Rank(h)) <= Size(h) + 1
// END SPEC
{
  match h
  case E =>
  case T(_, _, l, r) =>
    RankBound(l);
    RankBound(r);
    // WHY: the hypotheses alone do not give 2^Rank(r) <= 2^Rank(l), a Pow2 fact at two numbers.
    Pow2Mono(Rank(r), Rank(l));
}

// MILESTONE (optional: change or delete)
// 2^i <= 2^j when i <= j.
lemma {:induction false} Pow2Mono(i: nat, j: nat)
  requires i <= j
  ensures Pow2(i) <= Pow2(j)
{
  if i < j {
    Pow2Mono(i, j - 1);
  }
}

/* SKELETON · MergeSteps
  1. The milestone StepsRank, Steps(a, b) <= Rank(a) + Rank(b), by an induction whose case
     split is Steps' own: one hypothesis call in each recursive case. Dafny's default order for
     a lemma (a, then b) accepts the calls Steps itself makes. Each step uses up one unit of
     rank. Keep its {:induction false}.                                                       R8
  2. The milestone Log2Bound, Pow2(k) <= n ==> k <= Log2(n), by induction on k: one call, for
     k > 0, at arguments that match how Log2(n) unfolds and still meet the requires.          R9
  3. MergeSteps chains them, one lemma call per link: Steps(a, b) is bounded by the two ranks,
     and each rank by its Log2 term. For each Log2Bound call, choose k and n so that its
     ensures is that link; its requires is then the ensures of another spec lemma: call that
     one too.                                                                                 W1
  Checkpoints. In StepsRank, without either call: "a postcondition could not be proved on this
  return path" on its ensures, at the branch that lost its call (`} else if a.key <= b.key {`
  or `} else {`). In Log2Bound without its call: the same error on its ensures, at
  `if k > 0 {`. In MergeSteps without the StepsRank call, or without one Log2Bound call: the
  same error on `ensures Steps(a, b) <= Log2(Size(a) + 1) + Log2(Size(b) + 1)`, at the body's
  opening brace. Without the RankBound call for a: "a precondition for this call could not be
  proved" at the Log2Bound call for a, related location `requires Pow2(k) <= n`.
*/

// BEGIN SPEC
ghost function Steps(a: Heap, b: Heap): nat
{
  if a.E? || b.E? then 0
  else if a.key <= b.key then 1 + Steps(a.right, b)
  else 1 + Steps(a, b.right)
}

ghost function Log2(n: nat): nat { if n <= 1 then 0 else 1 + Log2(n / 2) }

lemma MergeSteps(a: Heap, b: Heap)
  requires Leftist(a) && Leftist(b)
  ensures Steps(a, b) <= Log2(Size(a) + 1) + Log2(Size(b) + 1)
// END SPEC
{
  StepsRank(a, b);
  // WHY: Log2Bound's requires Pow2(k) <= n is RankBound's ensures.
  RankBound(a);
  RankBound(b);
  Log2Bound(Rank(a), Size(a) + 1);
  Log2Bound(Rank(b), Size(b) + 1);
}

// MILESTONE (optional: change or delete)
// Each recursive call of the merge walks one node down a right spine.
lemma {:induction false} StepsRank(a: Heap, b: Heap)
  requires Leftist(a) && Leftist(b)
  ensures Steps(a, b) <= Rank(a) + Rank(b)
{
  if a.E? || b.E? {
  } else if a.key <= b.key {
    StepsRank(a.right, b);
  } else {
    StepsRank(a, b.right);
  }
}

// MILESTONE (optional: change or delete)
// Log2 undoes Pow2 from below.
lemma {:induction false} Log2Bound(k: nat, n: nat)
  requires Pow2(k) <= n
  ensures k <= Log2(n)
{
  if k > 0 {
    Log2Bound(k - 1, n / 2);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Merge follows the two right spines (at an arbitrary node, its frozen decreases accepts only
    that) and rebuilds each node with Make; HeapOrd of each new node needs one fact you assert (R1,
    R2, R3). Insert, FindMin and DeleteMin are one line each, built on Merge, Make and the root (R4,
    R5). RankBound and MergeSteps are facts about ranks: a node's rank is its right child's plus 1,
    and its left child's rank is at least its right child's.
H2. Merge: in the branch that keeps a's root x, assert x is below every key of b; in the other,
    b's root below every key of a (R3). RankBound: induction on h with both hypotheses written,
    plus Pow2Mono at the two child ranks (R6, R7). MergeSteps: Steps(a, b) <= Rank(a) + Rank(b)
    by induction along Steps' branches (R8), Pow2(k) <= n ==> k <= Log2(n) by induction on k
    (R9), then chain them with RankBound (W1).
H3. Merge, both nonempty:
      if x <= y then assert forall z :: z in Elems(b) ==> x <= z; Make(x, al, Merge(ar, b))
      else assert forall z :: z in Elems(a) ==> y <= z; Make(y, bl, Merge(a, br))
    Insert: Merge(h, Make(x, E, E))   FindMin: h.key   DeleteMin: Merge(h.left, h.right)
    RankBound, case T(_, _, l, r): RankBound(l); RankBound(r); Pow2Mono(Rank(r), Rank(l));
    Pow2Mono: if i < j { Pow2Mono(i, j - 1); }   Log2Bound: if k > 0 { Log2Bound(k - 1, n / 2); }
    StepsRank: StepsRank(a.right, b); in the a.key <= b.key branch, StepsRank(a, b.right); in the other
    MergeSteps: StepsRank(a, b); RankBound(a); RankBound(b);
                Log2Bound(Rank(a), Size(a) + 1); Log2Bound(Rank(b), Size(b) + 1);
*/
