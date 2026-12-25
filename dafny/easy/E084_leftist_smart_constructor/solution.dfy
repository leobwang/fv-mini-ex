// E084 | Leftist smart constructor | 2-3 min | datatype, cached field, representation invariant, smart constructor, multiset
// GOAL
//   A leftist heap is a tree E | T(rank, key, left, right) in which every node caches its rank:
//   the number of nodes on its right spine (go right until E). Rank(h) reads that cache (0 for E).
//   Leftist(h), the invariant, checks at every node that Rank(right) <= Rank(left) and that the
//   cached rank is Rank(right) + 1. Elems(h) is the multiset of keys. Write Make(k, a, b): a node
//   with key k and children a and b, in the order that keeps Leftist, with the right cached rank.
//   The ensures ask for a and b themselves as the two children, in one of the two orders. (Keys are
//   unordered here: heap order comes later, in the leftist heap's merge.)
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Make
  1. Read the two children's ranks with Rank(a) and Rank(b). Not a.rank: E has no rank field.  R1
  2. The child with the smaller rank goes on the right (Leftist wants Rank(right) <= Rank(left)).
     One if-then-else on the two ranks; each branch builds one node T(…, k, …, …).               R4
  3. In each branch, cache the rank the invariant checks: the RIGHT child's rank plus 1.     R2, R3
  4. Nothing else: Leftist of the children is the requires, and Elems does not care about the
     order of the two children.                                                              R3, R4
  Checkpoints. Without the if (always T(Rank(b) + 1, k, a, b)): one error, "a postcondition
  could not be proved on this return path" on Leftist(Make(k, a, b)), with the related location
  Rank(r) <= Rank(l) in Leftist. The rank of the LEFT child plus 1 in a branch: the same error,
  related location n == Rank(r) + 1. b.rank for Rank(b): "destructor 'rank' can only be applied
  to datatype values constructed by 'T'".
*/

// BEGIN SPEC
datatype Heap = E | T(rank: nat, key: int, left: Heap, right: Heap)

function Rank(h: Heap): nat { if h.E? then 0 else h.rank }

ghost function Elems(h: Heap): multiset<int> {
  match h
  case E => multiset{}
  case T(_, k, l, r) => multiset{k} + Elems(l) + Elems(r)
}

ghost predicate Leftist(h: Heap) {
  match h
  case E => true
  case T(n, _, l, r) => Leftist(l) && Leftist(r) && Rank(r) <= Rank(l) && n == Rank(r) + 1
}

function Make(k: int, a: Heap, b: Heap): Heap
  requires Leftist(a) && Leftist(b)
  ensures Leftist(Make(k, a, b))
  ensures Make(k, a, b).T? && Make(k, a, b).key == k
  ensures (Make(k, a, b).left, Make(k, a, b).right) in {(a, b), (b, a)}
  ensures Elems(Make(k, a, b)) == multiset{k} + Elems(a) + Elems(b)
// END SPEC
{
  // WHY: the child with the smaller rank goes right, and the cache is the right child's rank + 1.
  if Rank(b) <= Rank(a) then T(Rank(b) + 1, k, a, b)
  else T(Rank(a) + 1, k, b, a)
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Look at what Leftist checks at one node: which child may have the bigger rank, and which
    child's rank the cache is computed from (R2, R3).
H2. Compare Rank(a) and Rank(b) with one if-then-else (R4); put the smaller-rank child on the right
    and cache its rank plus 1 (R3). Use Rank, not .rank (R1).
H3. if Rank(b) <= Rank(a) then T(Rank(b) + 1, k, a, b) else T(…, k, b, a)
*/
