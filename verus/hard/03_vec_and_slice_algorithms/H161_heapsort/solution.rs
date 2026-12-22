// H161 | Heapsort on a slice | 1.5-2 h | binary max-heap on a prefix of a slice, sift-down with an end bound and a frame clause, opaque predicate with local reveal, bound quantified over u64, extraction loop with a cross invariant, to_multiset, milestones [R22]
// GOAL
//   Sort the slice s in place by heapsort, in three functions. The slice is read as a binary tree:
//   the entry at index i > 0 has its parent at parent(i) = (i - 1) / 2, so the children of k are
//   2k + 1 and 2k + 2. max_heap(s, end) says that the first `end` entries form a max-heap: for
//   0 < i < end, the parent's entry is >= the entry at i. old(s) and final(s) are s on entry and on
//   return, and s@ is the sequence of its entries. t.to_multiset() is the bag of t's entries (order
//   ignored, copies counted), so equal multisets mean the same entries rearranged. sorted(t) says
//   that every entry of t is <= every later entry.
//   Sifting an entry down means: exchange it with its larger child, again and again, until it is >=
//   its children or has none.
//   build_heap(s): rearrange s into a max-heap, bottom-up: with n = s.len(), sift down the entry at
//   every index from n / 2 - 1 to 0. (The entries from n / 2 on have no children.)
//   pop_max(s, end): s[0..end] is a heap. Move its largest entry, the root, to index end - 1, and
//   make s[0..end - 1] a heap again. The entries from index end on stay as they are.
//   heapsort(s): build the heap, then pop the maximum again and again. The heap shrinks at the front
//   of the slice while the sorted part grows behind it.
//   The bound s.len() <= usize::MAX / 2 keeps the child index 2k + 1 from overflowing. `s.swap(i, j)`
//   is not supported by Verus at this pin: use the given fn swap. Running time is not part of the
//   spec, so a slower correct body is accepted too; the milestones follow heapsort.
//
// GUIDE
//   Entries R1–R9 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each of the three functions below has a SKELETON: the order in which those entries are used.
//   To try a checkpoint, make the change in a copy of this file and run `tools/check-file <copy>`.

use vstd::prelude::*;

verus! {

/* SKELETON · build_heap
  The definitions, swap and lemma_sift_done below the spec are given, proved. The first two
  milestones do the work here; build_heap itself is a short loop.
  1. Read heap_from(s, lo, end): the heap order, only for edges whose parent index is >= lo. And
     heap_except(s, lo, k, end), sift_down's loop invariant: the same without the edges from k to
     its children, plus one clause that says what must hold around k. It is opaque.             R1
  2. Milestone lemma_sift_step: one exchange moves the exception from k to its child c. With the
     body of heap_except known, the verifier does the rest.                                     R1
  3. Milestone sift_down: a position k: usize, starting at lo.
     a. Before the loop: heap_except at k = lo, from the requires, with a reveal that stays
        local.                                                                                 R2
     b. A `loop` with two breaks and a loop `ensures`, heap_from(s@, lo as int, end as int).    R4
        Break when k has no child (2 * k + 1 >= end), or when s[k] is >= its larger child c.
        Before each break, lemma_sift_done turns heap_except into the loop's ensures.            W1
     c. Otherwise call lemma_sift_step on s@ as it is now, then swap(s, k, c), then k = c.       R3
     d. Invariants, by role:
          the length is the one on entry
          lo <= k < end, with the requires on end and s.len() restated (2 * k + 1!)
          the exception sits at k:          heap_except(s@, …)                                 R3
          the multiset is the one on entry  (swap's ensures keeps it)
          the cells from end on are those on entry                                             R6 W1
          every bound on the prefix survives: sift_down's last ensures, with s@ for final(s)@  R5 W1
        `decreases end - k`.
  4. build_heap: n = s.len(), and i: usize starts at n / 2. `while i > 0`: first i = i - 1, then
     sift_down(s, i, n). Invariants: s.len() == n (enough for the length ensures too: n never
     changes, so it is still old(s).len()); n's upper bound, restated; i <= n / 2; the heap order
     from i up (heap_from); the multiset. `decreases i`. On entry the heap order holds by itself,
     since no edge has its parent at n / 2 or above; at i == 0 it is max_heap.                  R8
  Checkpoints (measured on the solution).
    lemma_sift_step without its reveal: "postcondition not satisfied".
    sift_down. Without step a: "invariant not satisfied before loop" on heap_except. Without the
    lemma_sift_done before a break: "loop invariant not satisfied" at that `break`. Without the
    lemma_sift_step call: "invariant not satisfied at end of loop body" on heap_except; with the
    call after the swap, the same and "precondition not satisfied" on the call. With c always the
    left child: "precondition not satisfied" on both lemmas, on their 2 * k + 2 clause. Without the
    loop's ensures, or without the invariant for the length, the multiset, the frame or the bounds:
    "postcondition not satisfied" on the matching ensures. Without `<= usize::MAX / 2` in the
    invariant: "possible arithmetic underflow/overflow" on 2 * k + 1.
    build_heap. Without n's bound or i <= n / 2: "precondition not satisfied" on
    sift_down(s, i, n). Without s.len() == n: the same, and "postcondition not satisfied" on the
    length and on max_heap. Without the heap_from invariant: "precondition not satisfied" on
    sift_down(s, i, n), and "postcondition not satisfied" on max_heap. With i = i - 1 after the
    call: "invariant not satisfied at end of loop body" on heap_from. Without a `decreases`: "loop
    must have a decreases clause".
    "recommendation not met" notes may appear next to these errors and are not extra errors.
*/
// BEGIN SPEC
spec fn parent(i: int) -> int {
    (i - 1) / 2
}

// The prefix s[0], ..., s[end - 1] is a max-heap.
spec fn max_heap(s: Seq<u64>, end: int) -> bool {
    forall|i: int| 0 < i < end ==> #[trigger] s[parent(i)] >= #[trigger] s[i]
}

fn build_heap(s: &mut [u64])
    requires
        s.len() <= usize::MAX / 2,
    ensures
        final(s).len() == old(s).len(),
        max_heap(final(s)@, final(s).len() as int),
        final(s)@.to_multiset() == old(s)@.to_multiset(),
// END SPEC
{
    let n = s.len();
    let mut i = n / 2;
    while i > 0
        invariant
            s.len() == n,
            n <= usize::MAX / 2,
            i <= n / 2,
            heap_from(s@, i as int, n as int),
            s@.to_multiset() == old(s)@.to_multiset(),
        decreases i,
    {
        i = i - 1;
        sift_down(s, i, n);
    }
}

/* SKELETON · pop_max
  1. Milestone lemma_root_max: the root is >= every entry of the heap. Recursion on parent(i),
     and nothing to do at i == 0.                                                              R7
  2. Name the root: `let ghost b = s[0];`. Every entry of the prefix is <= b: an `assert forall`
     over the indexes, each by lemma_root_max. Do this before anything moves.                  R7
  3. swap(s, 0, end - 1): the root is where it belongs. Only the entry at 0 may now be out of
     place, so the heap order from parent index 1 up still holds by itself.
  4. sift_down(s, 0, end - 1) repairs the heap in front of it. It requires a nonempty prefix, so
     guard the call.
  5. After the call the verifier knows only sift_down's ensures. The frame says that the root
     still sits at end - 1 (R6). That the entries in front of it are still <= b comes from the
     quantified bound: state below(…) for the prefix and b just before the call.               R5 R6
  Checkpoints (measured on the solution, whose only asserts are those of steps 2 and 5. An extra
  assert of your own may fail first, or move an error to another clause).
    lemma_root_max without the recursive call: "postcondition not satisfied"; without the i > 0
    guard around it: "could not prove termination" and "precondition not satisfied" (if you also
    assert the link s[parent(i)] >= s[i] before the call, "assertion failed" there replaces the
    precondition error). In step 2,
    without the lemma call: "assertion failed" on the assert forall; without the whole assert
    forall: "assertion failed" on step 5's assert. Without the guard: "precondition not satisfied"
    on sift_down. Without the sift_down call: "postcondition not satisfied" on
    `max_heap(final(s)@, end - 1)`. Without step 5's assert, or with sift_down's ensures about
    bounds deleted: "postcondition not satisfied" on the clause `final(s)[k] <= final(s)[end - 1]`.
    With sift_down's frame ensures deleted: the same error on that clause and on
    `final(s)[end - 1] == old(s)[0]`. With step 5's assert after the call instead of before it:
    "assertion failed" on that assert.
*/
// BEGIN SPEC
fn pop_max(s: &mut [u64], end: usize)
    requires
        1 <= end <= s.len() <= usize::MAX / 2,
        max_heap(s@, end as int),
    ensures
        final(s).len() == old(s).len(),
        final(s)@.to_multiset() == old(s)@.to_multiset(),
        final(s)[end - 1] == old(s)[0],
        forall|k: int| 0 <= k < end ==> #[trigger] final(s)[k] <= final(s)[end - 1],
        max_heap(final(s)@, end - 1),
        forall|k: int| end <= k < final(s).len() ==> final(s)[k] == old(s)[k],
// END SPEC
{
    let ghost b = s[0];
    assert forall|i: int| 0 <= i < end implies s[i] <= b by {
        lemma_root_max(s@, end as int, i);
    }
    swap(s, 0, end - 1);
    // WHY: with end == 1 no cell is left to sift, and sift_down requires lo < end.
    if end > 1 {
        // WHY: this mentions below(s@, end - 1, b), the trigger of sift_down's last ensures.
        assert(below(s@, end - 1, b));
        sift_down(s, 0, end - 1);
    }
}

/* SKELETON · heapsort
  1. build_heap(s). The heap is the whole slice, and the sorted part is empty.
  2. A countdown: end: usize starts at s.len(); `while end > 1`: pop_max(s, end), then
     end = end - 1. `decreases end`.                                                           R8 W2
  3. Invariants, by role:
       the length is the one on entry
       end <= s.len(), and the bound on s.len() restated
       the front is a heap:      max_heap on the first `end` entries
       the back is sorted:       every pair i < j of indexes from end on is in order             R9
       the creative one:         how the front and the back relate. Ask what must be known so
                                 that the popped root may be put in front of the back.          R9 W2
       the multiset is the one on entry
  4. After the loop end <= 1. The invariants give sorted(s@) by themselves: the front has at most
     one entry.
  Checkpoints (measured on the solution). Without the relation between front and back: "invariant
  not satisfied at end of loop body" on the invariant for the back, and "postcondition not
  satisfied" on `sorted(final(s)@)`. Without the invariant for the back: only the latter. Without
  the heap invariant or the bounds on end: "precondition not satisfied" on pop_max(s, end). Without
  the length or the multiset: "postcondition not satisfied" on that ensures. Without build_heap(s):
  "invariant not satisfied before loop" on the heap.
*/
// BEGIN SPEC
spec fn sorted(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j]
}

fn heapsort(s: &mut [u64])
    requires
        s.len() <= usize::MAX / 2,
    ensures
        final(s).len() == old(s).len(),
        sorted(final(s)@),
        final(s)@.to_multiset() == old(s)@.to_multiset(),
// END SPEC
{
    build_heap(s);
    let mut end = s.len();
    while end > 1
        invariant
            s.len() == old(s).len(),
            end <= s.len() <= usize::MAX / 2,
            max_heap(s@, end as int),
            forall|i: int, j: int| end <= i < j < s.len() ==> s[i] <= s[j],
            forall|i: int, j: int| 0 <= i < end <= j < s.len() ==> s[i] <= s[j],
            s@.to_multiset() == old(s)@.to_multiset(),
        decreases end,
    {
        pop_max(s, end);
        end = end - 1;
    }
}

// ---- given: definitions and helpers for the milestones ------------------------------------------

// The heap order on the prefix [0, end), only for the edges whose parent index is >= lo.
// heap_from(s, 0, end) is max_heap(s, end).
spec fn heap_from(s: Seq<u64>, lo: int, end: int) -> bool {
    forall|i: int| 0 < i < end && parent(i) >= lo ==> #[trigger] s[parent(i)] >= #[trigger] s[i]
}

// sift_down's loop invariant while the entry being sifted sits at k. Every edge of heap_from
// holds except those from k to its children, and if k > lo, then k's parent is >= k's children.
// Opaque: only a proof that says reveal(heap_except) sees this body.
#[verifier::opaque]
spec fn heap_except(s: Seq<u64>, lo: int, k: int, end: int) -> bool {
    &&& forall|i: int| 0 < i < end && parent(i) >= lo && parent(i) != k
            ==> #[trigger] s[parent(i)] >= #[trigger] s[i]
    &&& k > lo ==> forall|i: int| 0 < i < end && parent(i) == k ==> s[parent(k)] >= #[trigger] s[i]
}

// No entry of the prefix [0, end) is larger than b.
spec fn below(s: Seq<u64>, end: int, b: u64) -> bool {
    forall|i: int| 0 <= i < end ==> s[i] <= b
}

// Exchange s[i] and s[j] (E084's swap); the multiset stays the same.
fn swap(s: &mut [u64], i: usize, j: usize)
    requires
        i < s.len(),
        j < s.len(),
    ensures
        final(s)@ == old(s)@.update(i as int, old(s)@[j as int]).update(j as int, old(s)@[i as int]),
        final(s)@.to_multiset() == old(s)@.to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let t = s[i];
    s[i] = s[j];
    s[j] = t;
}

// The sift stops at k: when k is >= its children, the exception is gone.
proof fn lemma_sift_done(s: Seq<u64>, lo: int, k: int, end: int)
    requires
        0 <= lo <= k < end <= s.len(),
        heap_except(s, lo, k, end),
        2 * k + 1 < end ==> s[k] >= s[2 * k + 1],
        2 * k + 2 < end ==> s[k] >= s[2 * k + 2],
    ensures
        heap_from(s, lo, end),
{
    reveal(heap_except);
}

// MILESTONE (optional: change or delete)
// One pass of the sift: exchanging k with its larger child c moves the exception from k to c.
proof fn lemma_sift_step(s: Seq<u64>, lo: int, k: int, c: int, end: int)
    requires
        0 <= lo <= k < c < end <= s.len(),
        heap_except(s, lo, k, end),
        c == 2 * k + 1 || c == 2 * k + 2,
        s[c] > s[k],
        2 * k + 1 < end ==> s[c] >= s[2 * k + 1],
        2 * k + 2 < end ==> s[c] >= s[2 * k + 2],
    ensures
        heap_except(s.update(k, s[c]).update(c, s[k]), lo, c, end),
{
    reveal(heap_except);
}

// MILESTONE (optional: change or delete)
// Sift the entry at lo down inside [0, end): the edges with parent index >= lo + 1 hold before,
// those with parent index >= lo after. The cells from end on stay, and so does every bound b on
// the prefix.
fn sift_down(s: &mut [u64], lo: usize, end: usize)
    requires
        lo < end <= s.len() <= usize::MAX / 2,
        heap_from(s@, lo + 1, end as int),
    ensures
        final(s).len() == old(s).len(),
        final(s)@.to_multiset() == old(s)@.to_multiset(),
        heap_from(final(s)@, lo as int, end as int),
        forall|k: int| end <= k < final(s).len() ==> final(s)[k] == old(s)[k],
        forall|b: u64| #![trigger below(old(s)@, end as int, b)]
            below(old(s)@, end as int, b) ==> below(final(s)@, end as int, b),
{
    let mut k = lo;
    assert(heap_except(s@, lo as int, lo as int, end as int)) by {
        reveal(heap_except);
    }
    loop
        invariant
            s.len() == old(s).len(),
            lo <= k < end <= s.len() <= usize::MAX / 2,
            heap_except(s@, lo as int, k as int, end as int),
            s@.to_multiset() == old(s)@.to_multiset(),
            forall|j: int| end <= j < s.len() ==> s[j] == old(s)[j],
            forall|b: u64| #![trigger below(old(s)@, end as int, b)]
                below(old(s)@, end as int, b) ==> below(s@, end as int, b),
        ensures
            heap_from(s@, lo as int, end as int),
        decreases end - k,
    {
        let l = 2 * k + 1;
        if l >= end {
            proof { lemma_sift_done(s@, lo as int, k as int, end as int); }
            break;
        }
        let c = if l + 1 < end && s[l + 1] > s[l] { l + 1 } else { l };
        if s[k] >= s[c] {
            proof { lemma_sift_done(s@, lo as int, k as int, end as int); }
            break;
        }
        proof { lemma_sift_step(s@, lo as int, k as int, c as int, end as int); }
        swap(s, k, c);
        k = c;
    }
}

// MILESTONE (optional: change or delete)
// The root of a heap is its largest entry.
proof fn lemma_root_max(s: Seq<u64>, end: int, i: int)
    requires
        max_heap(s, end),
        0 <= i < end <= s.len(),
    ensures
        s[i] <= s[0],
    decreases i,
{
    if i > 0 {
        lemma_root_max(s, end, parent(i));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Work in the order of the SKELETONs: lemma_sift_step (one line, R1), sift_down (W1 on a tree:
    a break when the exception is gone, the step lemma before each swap), build_heap (R8's
    countdown), lemma_root_max (R7), pop_max, heapsort (W2 with pop_max as the helper).
H2. sift_down: the larger child is
      let l = 2 * k + 1;  let c = if l + 1 < end && s[l + 1] > s[l] { l + 1 } else { l };
    (after the break for l >= end). Its invariants repeat the ensures with s for final(s), and
    heap_except(s@, lo, k, end) takes the place of heap_from (R3, W1). pop_max: the bound b is the
    old root; it holds for the prefix before the swap (R7), so also after it, and sift_down keeps it
    (R5). heapsort: the popped root is >= the whole front, and it may go in front of the back only
    if it is <= every entry there. So every entry of the front must be <= every entry of the
    back (R9).
H3. sift_down, before the loop:
        assert(heap_except(s@, lo as int, lo as int, end as int)) by { reveal(heap_except); }
      invariant
        s.len() == old(s).len(), lo <= k < end <= s.len() <= usize::MAX / 2,
        heap_except(s@, lo as int, k as int, end as int),
        s@.to_multiset() == old(s)@.to_multiset(),
        forall|j: int| end <= j < s.len() ==> s[j] == old(s)[j],
        forall|b: u64| #![trigger below(old(s)@, end as int, b)]
            below(old(s)@, end as int, b) ==> below(s@, end as int, b),
    build_heap: invariant heap_from(s@, i as int, n as int), with s.len() == n,
        n <= usize::MAX / 2, i <= n / 2 and the multiset.
    pop_max, after swap(s, 0, end - 1):
        if end > 1 { assert(below(s@, end - 1, b)); sift_down(s, 0, end - 1); }
    heapsort, the invariant that relates front and back:
        forall|i: int, j: int| 0 <= i < end <= j < s.len() ==> s[i] <= s[j],
*/
