// H038 | Binary heap: pop-min and heapify | 45-90 min | binary min-heap, sift-down, bottom-up heapify, loop with break and ensures, invariant with a lower bound, to_multiset, Vec::pop
// GOAL
//   A min-heap stored in a sequence s: the entry at index i > 0 has its parent at index
//   parent(i) = (i - 1) / 2 (so the children of k are 2k + 1 and 2k + 2), and is_heap(s) says
//   s[parent(i)] <= s[i] for every 0 < i < s.len(). heap_from(s, lo) says the same only for the
//   edges whose parent index is >= lo, so heap_from(s, 0) is is_heap(s). s.to_multiset() is the
//   multiset of s's entries (which values, how often); m.contains(r) says r is in m, and
//   m.remove(r) is m with one copy of r taken out. a =~= b says the sequences a and b are equal
//   entry by entry (same length, same entry at each index). *old(v) is the Vec at the call,
//   *final(v) the Vec at the return.
//   heapify(v): rearrange any Vec into a heap with the same multiset, bottom-up: sift down every
//   index from n/2 - 1 down to 0. pop_min(v): remove and return the smallest entry of a heap: move
//   the last entry to the root, pop the old root off the end, sift the new root down.
//   lemma_root_min (E094) is given, already proved: call it.
//
// GUIDE
//   Entries R1–R6, W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · heapify
  The three milestones below do the work: swap exchanges two entries, sift_down sifts one index
  down, and down_from is sift_down's loop invariant, which you write. heapify is a short loop.
  1. swap: switch on the to_multiset facts (first line), read v[i] and v[j] into two locals,
     write each into the other place with v.set (M079's swap).                                R5
  2. sift_down(v, lo): a position k: usize, starting at lo, and a `loop` that stops with `break`
     when k has no child (2k + 1 >= n) or when v[k] is <= its smaller child c. Otherwise
     swap(v, k, c), then k = c. c is the left child 2k + 1, or the right child 2k + 2 when it
     exists and is smaller.                                                                   R1, R2
  3. sift_down's invariant:
       v.len() == n, and n < usize::MAX / 2 restated, so 2 * k + 1 cannot overflow            R3
       lo <= k < n
       the multiset is the one at the call (swap's ensures keeps it)
       down_from(v@, lo as int, k as int), the milestone predicate, with two clauses:
         - heap_from's forall with the edges out of k (parent(i) == k) left out: the entry
           being sifted sits at k and may be larger than its children;
         - one more clause, only when k > lo: what must hold about k's children so that the
           swap moves the exception down without breaking another edge. Find it: list the
           edges the swap changes, and see which one the first clause does not cover.          R2
     The loop's `ensures` is heap_from(v@, lo as int), proved at each break; `decreases n - k`.
     W1 is the same walk on a tray, without swaps.                                             R2, W1
  4. heapify: i: usize starts at n / 2; `while i > 0`: first i = i - 1, then sift_down(v, i).
     Invariant: v.len() == n, the bound restated, i <= n / 2, the multiset, and
     heap_from(v@, i as int); `decreases i`. At the start the invariant holds by itself: no
     edge has its parent at n / 2 or above.                                                    R4
  5. After the loop i == 0, and heap_from(v@, 0) gives is_heap(v@) by itself.                  R4
  Checkpoints (measured on the solution). Without down_from's k > lo clause: "invariant not
  satisfied at end of loop body" on `down_from(v@, lo as int, k as int)`. Without the restated
  bound in sift_down: "possible arithmetic underflow/overflow" on `let l = 2 * k + 1;`. Without
  the loop's `ensures`: "postcondition not satisfied" on `heap_from(final(v)@, lo as int)`.
  Without `decreases n - k` (or heapify's `decreases i`): "loop must have a decreases clause",
  before verification. With c always the left child:
  "invariant not satisfied at end of loop body" on down_from, and "loop invariant not
  satisfied" at the second `break`. In heapify, without
  heap_from(v@, i as int): "postcondition not satisfied" on `is_heap(final(v)@)` and
  "precondition not satisfied" on `sift_down(v, i)`; without i <= n / 2: "precondition not
  satisfied" on `sift_down(v, i)`. In swap, without step 1's first line: "postcondition not
  satisfied" on the to_multiset ensures. The link between the exec index 2 * k + 1 (or + 2) and
  the spec parent(c) == k needs no line: the verifier makes it by itself.
*/
// BEGIN SPEC
spec fn parent(i: int) -> int {
    (i - 1) / 2
}

spec fn is_heap(s: Seq<u64>) -> bool {
    forall|i: int| 0 < i < s.len() ==> #[trigger] s[parent(i)] <= #[trigger] s[i]
}

spec fn heap_from(s: Seq<u64>, lo: int) -> bool {
    forall|i: int| 0 < i < s.len() && parent(i) >= lo ==> #[trigger] s[parent(i)] <= #[trigger] s[i]
}

proof fn lemma_root_min(s: Seq<u64>, i: int)
    requires
        is_heap(s),
        0 <= i < s.len(),
    ensures
        s[0] <= s[i],
    decreases i,
{
    if i > 0 {
        lemma_root_min(s, parent(i));
    }
}

fn heapify(v: &mut Vec<u64>)
    requires
        old(v).len() < usize::MAX / 2,
    ensures
        is_heap(final(v)@),
        final(v)@.to_multiset() == old(v)@.to_multiset(),
// END SPEC
{
    let n = v.len();
    let mut i = n / 2;
    while i > 0
        invariant
            v.len() == n,
            n < usize::MAX / 2,
            i <= n / 2,
            v@.to_multiset() == old(v)@.to_multiset(),
            heap_from(v@, i as int),
        decreases i,
    {
        i = i - 1;
        sift_down(v, i);
    }
}

/* SKELETON · pop_min
  1. Switch on the to_multiset facts (first line).                                            R5
  2. The answer is the old root, old(v)@[0]. It is <= every entry of the old heap: an
     `assert forall` over the old indexes, each by the given lemma_root_min. Mark the entry at
     the bound index with #[trigger] (old(v)@[0] has no bound variable, so Verus picks no
     trigger by itself). It speaks about old(v), so it may stand anywhere in the body.         R6
  3. n = v.len(); swap(v, 0, n - 1) moves the root to the end. Name v@ with `let ghost`, then
     `let r = v.pop().unwrap();`. One extensionality assert states the named sequence as the
     popped Vec plus r; the two multiset clauses then follow.                                  R5
  4. Every edge whose parent index is >= 1 is untouched (only index 0 changed, and the last
     index left), so heap_from(v@, 1) holds by itself. If v is not empty, sift_down(v, 0)
     repairs the root: guard the call, since sift_down requires 0 < v.len().                  R4
  Checkpoints (measured on the solution). Without the #[trigger] in the assert forall: "Could
  not automatically infer triggers for this quantifier", before verification. Without the lemma
  call inside the assert forall: "assertion failed" on the `assert forall`; without the whole
  assert forall: "postcondition not satisfied" on
  `forall|i: int| 0 <= i < old(v).len() ==> r <= old(v)@[i]`. Without the extensionality
  assert: "postcondition not satisfied" on the `.remove(r)` clause. Without step 1:
  "postcondition not satisfied" on the `.contains(r)` and the `.remove(r)` clauses. Without the
  guard: "precondition not satisfied" on `sift_down(v, 0)`; without the call: "postcondition
  not satisfied" on `is_heap(final(v)@)`.
*/
// BEGIN SPEC
fn pop_min(v: &mut Vec<u64>) -> (r: u64)
    requires
        is_heap(old(v)@),
        0 < old(v).len() < usize::MAX / 2,
    ensures
        is_heap(final(v)@),
        old(v)@.to_multiset().contains(r),
        final(v)@.to_multiset() == old(v)@.to_multiset().remove(r),
        forall|i: int| 0 <= i < old(v).len() ==> r <= old(v)@[i],
// END SPEC
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    proof {
        assert forall|i: int| 0 <= i < old(v).len() implies old(v)@[0] <= #[trigger] old(v)@[i] by {
            lemma_root_min(old(v)@, i);
        }
    }
    let n = v.len();
    swap(v, 0, n - 1);
    let ghost w = v@;
    let r = v.pop().unwrap();
    // WHY: pop gives v@ == w.drop_last(); the multiset fact is about push, so restate w as one.
    assert(w =~= v@.push(r));
    if v.len() > 0 {
        sift_down(v, 0);
    }
    r
}

// MILESTONE (optional: change or delete)
// Exchange v[i] and v[j]; the multiset stays the same (M079's swap).
fn swap(v: &mut Vec<u64>, i: usize, j: usize)
    requires
        i < old(v).len(),
        j < old(v).len(),
    ensures
        final(v)@ == old(v)@.update(i as int, old(v)@[j as int]).update(j as int, old(v)@[i as int]),
        final(v)@.to_multiset() == old(v)@.to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let a = v[i];
    let b = v[j];
    v.set(i, b);
    v.set(j, a);
}

// MILESTONE (optional: change or delete)
// sift_down's loop invariant while the entry being sifted sits at k: the edges with parent
// index >= lo hold, except those out of k, plus one clause about k's children when k > lo
// (SKELETON · heapify, step 3). Replace `true`.
spec fn down_from(s: Seq<u64>, lo: int, k: int) -> bool {
    &&& forall|i: int| 0 < i < s.len() && parent(i) >= lo && parent(i) != k
            ==> #[trigger] s[parent(i)] <= #[trigger] s[i]
    // WHY: the swap puts the smaller child's value at k, below k's parent; this clause says it
    // is >= v[parent(k)]. Without it the first clause is not kept by the loop.
    &&& k > lo ==> forall|i: int| 0 < i < s.len() && parent(i) == k
            ==> s[parent(k)] <= #[trigger] s[i]
}

// MILESTONE (optional: change or delete)
// Sift the entry at lo down: the edges with parent index >= lo + 1 hold before, those with
// parent index >= lo after; the length and the multiset are kept.
fn sift_down(v: &mut Vec<u64>, lo: usize)
    requires
        lo < old(v).len() < usize::MAX / 2,
        heap_from(old(v)@, lo + 1),
    ensures
        final(v).len() == old(v).len(),
        final(v)@.to_multiset() == old(v)@.to_multiset(),
        heap_from(final(v)@, lo as int),
{
    let n = v.len();
    let mut k = lo;
    loop
        invariant
            v.len() == n,
            n < usize::MAX / 2,
            lo <= k < n,
            v@.to_multiset() == old(v)@.to_multiset(),
            down_from(v@, lo as int, k as int),
        ensures
            heap_from(v@, lo as int),
        decreases n - k,
    {
        let l = 2 * k + 1;
        if l >= n {
            break;
        }
        let c = if l + 1 < n && v[l + 1] < v[l] { l + 1 } else { l };
        if v[k] <= v[c] {
            break;
        }
        swap(v, k, c);
        k = c;
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. heapify is R4's shape: i walks down from n / 2, and each pass's sift_down turns the claim
    from i + 1 into the claim from i. sift_down is W1's walk with swaps: a `loop` with two breaks
    and a loop `ensures` (R2), the smaller child (R1), the bound restated for 2 * k + 1 (R3).
    pop_min: swap the root to the end, pop it (R5), sift_down(v, 0), and lemma_root_min at every
    index (R6).
H2. down_from is M079's "heap except at k" turned around: in sift-down the entry being moved is
    the parent end of its edges, so leave out the edges OUT of k (parent(i) == k). After the swap
    the smaller child's value sits at k, so the edge from k's parent into k needs
    v[parent(k)] <= that value: while k > lo, every child of k is >= v[parent(k)]. At the start
    k == lo and that clause is vacuous; at a break, the edges out of k are in order.
H3. spec fn down_from(s: Seq<u64>, lo: int, k: int) -> bool {
        &&& forall|i: int| 0 < i < s.len() && parent(i) >= lo && parent(i) != k
                ==> #[trigger] s[parent(i)] <= #[trigger] s[i]
        &&& k > lo ==> forall|i: int| 0 < i < s.len() && parent(i) == k
                ==> s[parent(k)] <= #[trigger] s[i]
    }
    pop_min:
      assert forall|i: int| 0 <= i < old(v).len() implies old(v)@[0] <= #[trigger] old(v)@[i] by {
          lemma_root_min(old(v)@, i);
      }
      ... let ghost w = v@; let r = v.pop().unwrap(); assert(w =~= v@.push(r));
*/
