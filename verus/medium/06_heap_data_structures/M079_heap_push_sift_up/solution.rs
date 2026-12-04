// M079 | Binary heap push by sift-up | 15-20 min | binary min-heap, sift-up, invariant with an exception index, to_multiset, &mut Vec helper
// GOAL
//   A min-heap stored in a sequence s: the entry at index i > 0 has its parent at index
//   parent(i) = (i - 1) / 2, and is_heap(s) says s[parent(i)] <= s[i] for every 0 < i < s.len().
//   s.to_multiset() is the multiset of s's entries (which values, how often, in any order).
//   First write swap(v, i, j): exchange v[i] and v[j]; the multiset stays the same. Then write
//   push(v, x): add x to the heap v so that it is again a heap and its multiset is the old one plus
//   one copy of x. *old(v) is the Vec at the call, *final(v) the Vec at the return. Sift-up: append
//   x at the end, then swap it with its parent while the parent is larger.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · swap
  1. Switch on vstd's to_multiset facts in the body (the first line).                         R1, R2
  2. Read v[i] and v[j] into two locals, then write each into the other place with v.set.     R2
  Checkpoints (measured on the solution). Without step 1: "postcondition not satisfied" on
  the to_multiset ensures. The update ensures needs no line: the two sets give it by itself.
*/
// BEGIN SPEC
spec fn parent(i: int) -> int {
    (i - 1) / 2
}

spec fn is_heap(s: Seq<u64>) -> bool {
    forall|i: int| 0 < i < s.len() ==> #[trigger] s[parent(i)] <= #[trigger] s[i]
}

fn swap(v: &mut Vec<u64>, i: usize, j: usize)
    requires
        i < old(v).len(),
        j < old(v).len(),
    ensures
        final(v)@ == old(v)@.update(i as int, old(v)@[j as int]).update(j as int, old(v)@[i as int]),
        final(v)@.to_multiset() == old(v)@.to_multiset(),
// END SPEC
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let a = v[i];
    let b = v[j];
    v.set(i, b);
    v.set(j, a);
}

/* SKELETON · push
  1. Switch on the to_multiset facts (as in swap), then v.push(x): now the multiset is the old
     one with x inserted, and x sits at the last index.                                       R1
  2. A position k: usize, starting at that last index. One `while` loop moves x up: it runs
     while k > 0 and the entry at k's parent, index (k - 1) / 2, is larger than v[k]. The
     condition reads v, so the invariant must make both indexes valid; `decreases k`.          R3
  3. Body: swap(v, p, k) with p the parent index, then k = p. Call swap, do not inline it:
     swap's `ensures` is what keeps the multiset invariant.                                    R2, W1
  4. Invariants:
       k < v.len()                                     the reads in the condition              R3
       v@.to_multiset() == the old multiset plus x      kept by swap's ensures                W1
       heap except at k: is_heap's forall, with the edge into k (i == k) left out              R4
       one more clause, only when k > 0: what must hold about k's children so that the
       swap moves the exception up without breaking another edge. Find it: list the edges
       the swap changes, and see which one the clauses above do not cover.                    R4
  5. After the loop: nothing. Either k == 0 (no edge goes into the root) or v[parent(k)] <= v[k]
     (the loop condition is false), and with heap-except-at-k that is is_heap.                R3, R4
  Checkpoints (measured on the solution). Without step 1's first line: "invariant not
  satisfied before loop" on the multiset invariant. Without the k > 0 clause of step 4:
  "invariant not satisfied at end of loop body" on the heap-except-at-k invariant. Without
  k < v.len(): "precondition not satisfied" on both reads in the loop condition. Without
  `decreases k`: "loop must have a decreases clause". The link between the exec index
  (k - 1) / 2 and the spec parent(k) needs no line: the verifier makes it by itself.
*/
// BEGIN SPEC
fn push(v: &mut Vec<u64>, x: u64)
    requires
        is_heap(old(v)@),
        old(v).len() < usize::MAX,
    ensures
        is_heap(final(v)@),
        final(v)@.to_multiset() == old(v)@.to_multiset().insert(x),
// END SPEC
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    v.push(x);
    let mut k: usize = v.len() - 1;
    while k > 0 && v[(k - 1) / 2] > v[k]
        invariant
            k < v.len(),
            v@.to_multiset() == old(v)@.to_multiset().insert(x),
            forall|i: int| 0 < i < v.len() && i != k ==> #[trigger] v@[parent(i)] <= #[trigger] v@[i],
            // WHY: the swap puts the old v[parent(k)] at k, above k's children; this clause says
            // they are >= it. Without it the except-at-k clause is not maintained.
            k > 0 ==> forall|i: int|
                0 < i < v.len() && parent(i) == k ==> v@[parent(k as int)] <= #[trigger] v@[i],
        decreases k,
    {
        let p = (k - 1) / 2;
        swap(v, p, k);
        k = p;
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. swap is R2 on two arbitrary indexes. push is W1's shape: push x (R1), then a loop that calls
    swap (R2) and keeps the multiset and an except-at-k invariant (R4); it stops early when the
    parent is not larger (R3).
H2. Heap except at k: forall 0 < i < v.len() with i != k, v[parent(i)] <= v[i]. When the swap
    exchanges v[p] and v[k] (p = parent(k)), the edges out of k now start at the old v[p], so the
    extra clause says that every child of k is >= v[parent(k)] (only when k > 0: parent(0) == -1).
    At the start k is the last index and has no children, so it holds.
H3. The invariant (the loop condition and body are SKELETON steps 2 and 3):
        k < v.len(),
        v@.to_multiset() == old(v)@.to_multiset().insert(x),
        forall|i: int| 0 < i < v.len() && i != k ==> #[trigger] v@[parent(i)] <= #[trigger] v@[i],
        k > 0 ==> forall|i: int| 0 < i < v.len() && parent(i) == k ==> v@[parent(k as int)] <= #[trigger] v@[i],
*/
