// H085 | Slotted page delete and compaction | 1-1.5 h | slotted page, deleted-slot mark, recursive live-byte sum, induction lemma, frame lemma, two-index forall, ghost snapshot, invariant as a spec fn, loop body as a step fn
// GOAL
//   A slotted page p is PAGE = 128 bytes; le16(p, k) = p[k] + 256 * p[k + 1] reads a little-endian
//   u16. Header: nslots = le16(p, 0) is the number of slots, free_end = le16(p, 2) is where the
//   record area starts. Slot i sits at HDR + 4 * i (HDR = 4) and holds off = le16 there and
//   len = le16 two bytes later: record i is the bytes p[off .. off + len). Here off == 0 marks a
//   DELETED slot (no record starts at byte 0, the header); a slot with off != 0 is LIVE.
//   live_prefix(p, k) is the total len of the live slots among slots 0 .. k-1, and
//   live_bytes(p) = live_prefix(p, nslots). wf_d(p): the slot directory ends at or below
//   free_end <= PAGE, every live record lies in [free_end, PAGE), and the live records would fit
//   in the space after the directory.
//   delete(p, i): mark live slot i deleted; every other slot keeps its (off, len) and its bytes.
//   compact(p): return a new page q where every slot keeps its number, deleted slots stay
//   deleted, and every live record keeps its len and its bytes, but the records are packed
//   against PAGE: free_end(q) == PAGE - live_bytes(p), and q's live records do not overlap
//   (disjoint(q): for live slots j < k, one record ends at or before the other starts; wf_d
//   does not ask for this, compact must establish it). Disjoint records of total length
//   live_bytes inside [free_end, PAGE) fill it exactly, so the free space is one gap of maximal
//   size (compacted(p, q)). In delete p is `&mut`: old(p) is the page when delete is called,
//   final(p) the page when it returns. A frame clause is an ensures that says which bytes a write
//   leaves unchanged. A ghost value (`let ghost`) exists only for the proof, never at run time.
//   Holes: the two fns, inv (compact's loop invariant, a spec fn you write), and five milestones.
//
// GUIDE
//   Entries R1–R7 and the worked combinations W1–W2: one per construct, each an experiment
//   (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below have a SKELETON each: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
const PAGE: usize = 128;
const HDR: usize = 4;

spec fn le16(p: Seq<u8>, off: int) -> int {
    p[off] + 256 * p[off + 1]
}

spec fn nslots(p: Seq<u8>) -> int {
    le16(p, 0)
}

spec fn free_end(p: Seq<u8>) -> int {
    le16(p, 2)
}

spec fn slot_off(p: Seq<u8>, i: int) -> int {
    le16(p, HDR + 4 * i)
}

spec fn slot_len(p: Seq<u8>, i: int) -> int {
    le16(p, HDR + 4 * i + 2)
}

spec fn live_prefix(p: Seq<u8>, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else {
        live_prefix(p, k - 1) + if slot_off(p, k - 1) != 0 { slot_len(p, k - 1) } else { 0 }
    }
}

spec fn live_bytes(p: Seq<u8>) -> int {
    live_prefix(p, nslots(p))
}

spec fn wf_d(p: Seq<u8>) -> bool {
    &&& p.len() == PAGE
    &&& HDR + 4 * nslots(p) <= free_end(p) <= PAGE
    &&& forall|i: int| 0 <= i < nslots(p) && #[trigger] slot_off(p, i) != 0 ==>
            free_end(p) <= slot_off(p, i) && slot_off(p, i) + slot_len(p, i) <= PAGE
    &&& live_bytes(p) <= PAGE - (HDR + 4 * nslots(p))
}

spec fn disjoint(p: Seq<u8>) -> bool {
    forall|j: int, k: int| 0 <= j < k < nslots(p) && #[trigger] slot_off(p, j) != 0
        && #[trigger] slot_off(p, k) != 0 ==>
            slot_off(p, j) + slot_len(p, j) <= slot_off(p, k)
            || slot_off(p, k) + slot_len(p, k) <= slot_off(p, j)
}

spec fn compacted(p: Seq<u8>, q: Seq<u8>) -> bool {
    &&& wf_d(q)
    &&& disjoint(q)
    &&& nslots(q) == nslots(p)
    &&& free_end(q) == PAGE - live_bytes(p)
    &&& forall|i: int| 0 <= i < nslots(p) ==> {
            &&& (#[trigger] slot_off(q, i) == 0 <==> slot_off(p, i) == 0)
            &&& slot_off(p, i) != 0 ==> slot_len(q, i) == slot_len(p, i)
            &&& slot_off(p, i) != 0 ==> q.subrange(slot_off(q, i), slot_off(q, i) + slot_len(q, i))
                    == p.subrange(slot_off(p, i), slot_off(p, i) + slot_len(p, i))
        }
}
// END SPEC

// ---- Given (outside the spec: use them, change them, or ignore them) -------------------------
// E116's le16 writer, with its frame clause.
fn write_u16(p: &mut Vec<u8>, off: usize, x: u16)
    requires
        off + 1 < old(p).len(),
    ensures
        final(p).len() == old(p).len(),
        le16(final(p)@, off as int) == x,
        forall|i: int| 0 <= i < old(p).len() && i != off && i != off + 1 ==> final(p)[i] == old(p)[i],
{
    p.set(off, (x % 256) as u8);
    p.set(off + 1, (x / 256) as u8);
}

// M158's copy loop as a helper: q[dst .. dst + len) := p[src .. src + len), the rest of q kept.
fn copy_bytes(q: &mut Vec<u8>, dst: usize, p: &Vec<u8>, src: usize, len: usize)
    requires
        dst + len <= old(q).len(),
        src + len <= p.len(),
    ensures
        final(q).len() == old(q).len(),
        final(q)@.subrange(dst as int, dst + len) == p@.subrange(src as int, src + len),
        forall|k: int| 0 <= k < old(q).len() && !(dst <= k < dst + len) ==> final(q)[k] == old(q)[k],
{
    for j in 0..len
        invariant
            q.len() == old(q).len(),
            dst + len <= q.len(),
            src + len <= p.len(),
            q@.subrange(dst as int, dst + j) == p@.subrange(src as int, src + j),
            forall|k: int| 0 <= k < q.len() && !(dst <= k < dst + j) ==> q[k] == old(q)[k],
    {
        q.set(dst + j, p[src + j]);
    }
}

// moved(p, q, j): slot j of q is slot j of p after compaction (compacted's per-slot clause).
spec fn moved(p: Seq<u8>, q: Seq<u8>, j: int) -> bool {
    &&& (slot_off(q, j) == 0 <==> slot_off(p, j) == 0)
    &&& slot_off(p, j) != 0 ==> slot_len(q, j) == slot_len(p, j)
    &&& slot_off(p, j) != 0 ==> q.subrange(slot_off(q, j), slot_off(q, j) + slot_len(q, j))
            == p.subrange(slot_off(p, j), slot_off(p, j) + slot_len(p, j))
}

// below(q, k, j): slot k's record in q ends at or before slot j's record starts.
spec fn below(q: Seq<u8>, k: int, j: int) -> bool {
    slot_off(q, k) + slot_len(q, k) <= slot_off(q, j)
}

// placed(p, q, i, lo): slots 0 .. i-1 are moved, each live one's record lies in [lo, PAGE), and
// for live slots j < k < i, slot k's record lies below slot j's (records go down in slot order).
spec fn placed(p: Seq<u8>, q: Seq<u8>, i: int, lo: int) -> bool {
    &&& forall|j: int| 0 <= j < i ==> #[trigger] moved(p, q, j) && (slot_off(p, j) != 0 ==>
            lo <= slot_off(q, j) && slot_off(q, j) + slot_len(q, j) <= PAGE)
    &&& forall|j: int, k: int| 0 <= j < k < i && slot_off(p, j) != 0 && slot_off(p, k) != 0 ==>
            #[trigger] below(q, k, j)
}

// One more slot done: placed(.., i, hi) plus slot i's record in [lo, hi) gives placed(.., i + 1, lo).
proof fn lemma_placed_extend(p: Seq<u8>, q: Seq<u8>, i: int, lo: int, hi: int)
    requires
        0 <= i,
        lo <= hi,
        placed(p, q, i, hi),
        moved(p, q, i),
        slot_off(p, i) != 0 ==> lo <= slot_off(q, i) && slot_off(q, i) + slot_len(q, i) <= hi,
        hi <= PAGE,
    ensures
        placed(p, q, i + 1, lo),
{
    assert forall|j: int| 0 <= j < i + 1 implies #[trigger] moved(p, q, j) && (slot_off(p, j) != 0 ==>
        lo <= slot_off(q, j) && slot_off(q, j) + slot_len(q, j) <= PAGE) by {
        if j < i {
            assert(moved(p, q, j));
        }
    }
    assert forall|j: int, k: int| 0 <= j < k < i + 1 && slot_off(p, j) != 0 && slot_off(p, k) != 0
        implies #[trigger] below(q, k, j) by {
        assert(moved(p, q, j));
    }
}

/* SKELETON · delete
  1. Write 0 into slot i's off field: one write_u16 call at HDR + 4 * (i as usize). The ensures
     clauses about nslots, free_end, slot i and the other slots then hold with no step: the frame
     clause keeps every other byte, and the ensures' own terms fire the old wf_d's forall.
  2. wf_d(final(p)@) has two parts that need you. Its forall, for the new page:
       assert forall|j: int| 0 <= j < nslots(p@) && #[trigger] slot_off(p@, j) != 0 implies
           … by { … }
     (the body is wf_d's). Inside the block, one assert that mentions slot_off(old(p)@, j) fires
     the old wf_d's forall at j: the trigger sits in the guard, so asserting the guard is
     enough (R3). Slot i needs nothing: its guard is now false.                           R3
  3. Its live-bytes bound: the live bytes went down. Milestone lemma_live_subset says so (every
     slot live in the new page is live in the old one, with the same len); prove it by
     induction (R2) and call it in a proof block on old(p)@ and p@. Its requires holds with no
     step.                                                                                R2
  Checkpoints. Without the step-2 assert inside the `by` block: "assertion failed" at the
  assert forall. Without the whole assert forall: "postcondition not satisfied" on
  wf_d(final(p)@), pointing at wf_d's forall. Without step 3: "postcondition not satisfied" on
  wf_d(final(p)@), pointing at `live_bytes(p) <= PAGE - (HDR + 4 * nslots(p))`. Without the
  recursive call in lemma_live_subset: "postcondition not satisfied" on its ensures.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn delete(p: &mut Vec<u8>, i: u16)
    requires
        wf_d(old(p)@),
        i < nslots(old(p)@),
        slot_off(old(p)@, i as int) != 0,
    ensures
        wf_d(final(p)@),
        nslots(final(p)@) == nslots(old(p)@),
        free_end(final(p)@) == free_end(old(p)@),
        slot_off(final(p)@, i as int) == 0,
        forall|j: int| 0 <= j < nslots(old(p)@) && j != i ==> {
            &&& #[trigger] slot_off(final(p)@, j) == slot_off(old(p)@, j)
            &&& slot_len(final(p)@, j) == slot_len(old(p)@, j)
            &&& slot_off(old(p)@, j) != 0 ==> final(p)@.subrange(slot_off(final(p)@, j), slot_off(final(p)@, j) + slot_len(final(p)@, j))
                    == old(p)@.subrange(slot_off(old(p)@, j), slot_off(old(p)@, j) + slot_len(old(p)@, j))
        },
// END SPEC
{
    write_u16(p, HDR + 4 * (i as usize), 0);
    assert forall|j: int| 0 <= j < nslots(p@) && #[trigger] slot_off(p@, j) != 0 implies
        free_end(p@) <= slot_off(p@, j) && slot_off(p@, j) + slot_len(p@, j) <= PAGE by {
        // WHY: the old wf_d's forall fires only on the term slot_off(old(p)@, j).
        assert(slot_off(old(p)@, j) != 0);
    }
    proof { lemma_live_subset(old(p)@, p@, nslots(p@)); }
}

/* SKELETON · compact
  The plan: q starts as a copy of p; one pass per slot moves each live record to just below a
  write cursor cur that starts at PAGE; at the end free_end := cur. The proof is split so that
  each piece is a small verification query of its own: the loop body is the milestone fn step,
  the loop invariant is the spec fn inv (a hole), and the end is the milestone lemma_finish.
  1. n = nslots decoded from p (M157), q = p.clone() (then q@ == p@ is known: R5), and
     cur: usize = PAGE.                                                                  R5
  2. One loop, for i in 0..n, whose body is cur = step(&mut q, p, i, cur). Invariants:
       n == nslots(p@)                    restated, for step's requires i < nslots(p@)
       inv(p@, q@, i as int, cur as int)  everything else, packed in one spec fn          R6 W2
  3. inv (write its body): one conjunct per role, all needed by step or lemma_finish:
       p is well formed                     (step reads p; lemma_finish needs wf_d(p))
       q has PAGE bytes
       the cursor equation: cur is PAGE minus the live bytes of slots 0 .. i-1 (live_prefix)
       the cursor bounds: directory end (HDR + 4 * nslots) <= cur <= PAGE
       untouched bytes: q[k] == p[k] on the header (k < HDR) and on [HDR + 4 * i, cur): the
         slot entries not yet processed, and the gap
       the slots done: placed(p, q, i, cur) (given)
  4. step (milestone): let s = HDR + 4 * i, slot i's byte position; decode off from p[s],
     p[s + 1] and len from p[s + 2], p[s + 3] (M157). Then
       proof { lemma_live_prefix_le(p@, i + 1, nslots(p@)); }                             R1 W2
     It gives live_prefix(p@, i + 1) <= live_bytes(p@), so `cur - len` cannot underflow, and
     mentioning live_prefix(p@, i + 1) unfolds it one level, which mentions slot_off(p@, i) and
     so fires wf_d's forall at i (off + len <= PAGE). Live slot (off != 0): start = cur - len;
     copy_bytes(q, start, p, off, len); write_u16(q, s, start as u16) for the new off; then, in
     a proof block,
       lemma_placed_frame(p@, old(q)@, q@, i as int, cur as int)                          W1
       one `=~=` between q's new record bytes [start, start + len) and p's record bytes:
         moved(p@, q@, i) states that `==` inside a spec fn, so it needs the step         R4
       lemma_placed_extend(p@, q@, i as int, start as int, cur as int)    (given)
     and return start. Deleted slot: lemma_placed_extend(p@, q@, i as int, cur as int,
     cur as int); return cur. (The new record [start, cur) lies below every earlier one, which
     placed keeps in [cur, PAGE): that is how the records end up disjoint.)
  5. After the loop: let ghost q2 = q@ (R5); write_u16(&mut q, 2, cur as u16) (free_end); then
     proof { lemma_finish(p@, q2, q@, cur as int); }. lemma_finish (milestone):
       the frame lemma across the free_end write (bytes 2 and 3 lie below HDR)            W1
       an assert forall for wf_d(q)'s forall whose block is assert(moved(p, q, j)) (it fires
         placed at j); its conclusion should also state slot_off(p, j) != 0 and the len
       lemma_live_subset(p, q, n)                                                         R2
       an assert forall for disjoint(q): two indices j, k, both trigger terms of disjoint's
         guard marked; the block is assert(below(q, k, j)), which fires placed's pair forall
         (its guards slot_off(p, _) != 0 come from the previous assert forall)            R7
       an assert forall for compacted's per-slot forall, again with assert(moved(p, q, i)) as
         its block.
  6. lemma_placed_frame (milestone): an assert forall over j < i; in the block fire the old
     placed at j (assert(moved(p, q0, j))), and for a live slot add one `=~=` between q's and
     q0's record subranges (the record lies in [hi, PAGE), so no byte of it changed). Then an
     assert forall over pairs j < k < i (placed's second forall) whose block fires the old pair
     fact, assert(below(q0, k, j)): slot entries lie in [HDR, HDR + 4 * i).            W1 R4 R7
  Checkpoints (each measured by deleting one line or block from a working solution).
  - inv without the cursor equation: "possible arithmetic underflow/overflow" at
    `let start = cur - len;` and "precondition not satisfied" at lemma_placed_frame in step,
    plus "postcondition not satisfied" on compacted(p, q) in lemma_finish, pointing at
    `free_end(q) == PAGE - live_bytes(p)`.
  - inv without the untouched bytes: "precondition not satisfied" at both lemma_placed_extend
    calls, plus "postcondition not satisfied" on compacted(p, q).
  - inv without placed: "precondition not satisfied" at lemma_placed_frame (in step and in
    lemma_finish) and at lemma_placed_extend in the deleted branch, plus "postcondition not
    satisfied" on compacted(p, q).
  - step without the lemma_live_prefix_le call: "possible arithmetic underflow/overflow" at
    `let start = cur - len;` and "precondition not satisfied" at lemma_placed_frame (its frame
    clause on q[k]), plus "note: recommendation not met" at p's subrange in the `=~=` assert
    (off + len <= PAGE is gone) and Verus's note "not all errors may have been reported".
  - step without the `=~=` assert, or without the lemma_placed_frame call: "precondition not
    satisfied" at lemma_placed_extend in the live branch.
  - The loop without `n == nslots(p@)`: "precondition not satisfied" at the step call
    (`i < nslots(p@)`). compact without the lemma_finish call: "postcondition not satisfied" on
    compacted(p@, q@).
  - lemma_finish without the frame call: "assertion failed" at the first assert forall and at
    assert(moved(p, q, j)). Without that assert(moved(p, q, j)): "assertion failed" at the
    first assert forall's conclusion. Without lemma_live_subset: "postcondition not satisfied"
    on compacted(p, q), pointing at `live_bytes(p) <= PAGE - (HDR + 4 * nslots(p))`. Without
    the disjoint assert forall: the same postcondition, pointing at `disjoint(q)`. Without its
    assert(below(q, k, j)): "assertion failed" at that assert forall's conclusion. Without the
    last block's assert(moved(p, q, i)): "assertion failed" at the last assert forall.
  - lemma_placed_frame without the `=~=`: "assertion failed" at the first assert forall. Without
    assert(below(q0, k, j)): "assertion failed" at the pair assert forall. Without the whole
    pair assert forall: "postcondition not satisfied" on placed(p, q, i, hi), pointing at
    `#[trigger] below(q, k, j)`. All three also show "note: recommendation not met" at q[k] in
    the frame requires (a note, not an error).
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn compact(p: &Vec<u8>) -> (q: Vec<u8>)
    requires
        wf_d(p@),
    ensures
        compacted(p@, q@),
// END SPEC
{
    let n = p[0] as usize + 256 * (p[1] as usize);
    let mut q = p.clone();
    let mut cur: usize = PAGE;
    for i in 0..n
        invariant
            n == nslots(p@),
            inv(p@, q@, i as int, cur as int),
    {
        cur = step(&mut q, p, i, cur);
    }
    let ghost q2 = q@;
    write_u16(&mut q, 2, cur as u16);
    proof { lemma_finish(p@, q2, q@, cur as int); }
    q
}

// compact's loop invariant: yours to write (SKELETON step 3 lists the roles of its conjuncts).
spec fn inv(p: Seq<u8>, q: Seq<u8>, i: int, cur: int) -> bool {
    &&& wf_d(p)
    &&& q.len() == PAGE
    &&& cur == PAGE - live_prefix(p, i)
    &&& HDR + 4 * nslots(p) <= cur <= PAGE
    &&& forall|k: int| (0 <= k < HDR || HDR + 4 * i <= k < cur) ==> q[k] == p[k]
    &&& placed(p, q, i, cur)
}

// MILESTONE (optional: change or delete)
fn step(q: &mut Vec<u8>, p: &Vec<u8>, i: usize, cur: usize) -> (nc: usize)
    requires
        inv(p@, old(q)@, i as int, cur as int),
        i < nslots(p@),
    ensures
        inv(p@, final(q)@, i + 1, nc as int),
{
    let s = HDR + 4 * i;
    let off = p[s] as usize + 256 * (p[s + 1] as usize);
    let len = p[s + 2] as usize + 256 * (p[s + 3] as usize);
    // WHY: gives the room for the record (no underflow in cur - len) and, by unfolding
    // live_prefix(p@, i + 1), fires wf_d's forall at slot i.
    proof { lemma_live_prefix_le(p@, i + 1, nslots(p@)); }
    if off != 0 {
        let start = cur - len;
        copy_bytes(q, start, p, off, len);
        write_u16(q, s, start as u16);
        proof {
            lemma_placed_frame(p@, old(q)@, q@, i as int, cur as int);
            // WHY: moved(p@, q@, i) states this == inside a spec fn: it needs the =~=.
            assert(q@.subrange(start as int, start + len) =~= p@.subrange(off as int, off + len));
            lemma_placed_extend(p@, q@, i as int, start as int, cur as int);
        }
        start
    } else {
        proof { lemma_placed_extend(p@, q@, i as int, cur as int, cur as int); }
        cur
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_finish(p: Seq<u8>, q2: Seq<u8>, q: Seq<u8>, cur: int)
    requires
        inv(p, q2, nslots(p), cur),
        q.len() == q2.len(),
        le16(q, 2) == cur,
        forall|k: int| 0 <= k < q2.len() && k != 2 && k != 3 ==> q[k] == q2[k],
    ensures
        compacted(p, q),
{
    let n = nslots(p);
    lemma_placed_frame(p, q2, q, n, cur);
    assert forall|j: int| 0 <= j < n && #[trigger] slot_off(q, j) != 0 implies
        slot_off(p, j) != 0 && slot_len(q, j) == slot_len(p, j)
        && free_end(q) <= slot_off(q, j) && slot_off(q, j) + slot_len(q, j) <= PAGE by {
        assert(moved(p, q, j));
    }
    lemma_live_subset(p, q, n);
    assert forall|j: int, k: int| 0 <= j < k < n && #[trigger] slot_off(q, j) != 0
        && #[trigger] slot_off(q, k) != 0 implies
            slot_off(q, j) + slot_len(q, j) <= slot_off(q, k)
            || slot_off(q, k) + slot_len(q, k) <= slot_off(q, j) by {
        assert(below(q, k, j));
    }
    assert forall|i: int| 0 <= i < n implies {
        &&& (#[trigger] slot_off(q, i) == 0 <==> slot_off(p, i) == 0)
        &&& slot_off(p, i) != 0 ==> slot_len(q, i) == slot_len(p, i)
        &&& slot_off(p, i) != 0 ==> q.subrange(slot_off(q, i), slot_off(q, i) + slot_len(q, i))
                == p.subrange(slot_off(p, i), slot_off(p, i) + slot_len(p, i))
    } by {
        assert(moved(p, q, i));
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_placed_frame(p: Seq<u8>, q0: Seq<u8>, q: Seq<u8>, i: int, hi: int)
    requires
        q0.len() == PAGE,
        q.len() == PAGE,
        0 <= i,
        placed(p, q0, i, hi),
        forall|k: int| (HDR <= k < HDR + 4 * i || hi <= k < PAGE) ==> q[k] == q0[k],
    ensures
        placed(p, q, i, hi),
{
    assert forall|j: int| 0 <= j < i implies #[trigger] moved(p, q, j) && (slot_off(p, j) != 0 ==>
        hi <= slot_off(q, j) && slot_off(q, j) + slot_len(q, j) <= PAGE) by {
        assert(moved(p, q0, j));
        if slot_off(p, j) != 0 {
            // WHY: moved's subrange == sits inside a spec fn: it is not compared element by
            // element unless asked.
            assert(q.subrange(slot_off(q, j), slot_off(q, j) + slot_len(q, j))
                =~= q0.subrange(slot_off(q0, j), slot_off(q0, j) + slot_len(q0, j)));
        }
    }
    assert forall|j: int, k: int| 0 <= j < k < i && slot_off(p, j) != 0 && slot_off(p, k) != 0
        implies #[trigger] below(q, k, j) by {
        assert(below(q0, k, j));
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_live_prefix_le(p: Seq<u8>, k: int, n: int)
    requires
        0 <= k <= n,
    ensures
        live_prefix(p, k) <= live_prefix(p, n),
    decreases n,
{
    if k < n {
        lemma_live_prefix_le(p, k, n - 1);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_live_subset(p: Seq<u8>, q: Seq<u8>, n: int)
    requires
        0 <= n,
        forall|j: int| 0 <= j < n && #[trigger] slot_off(q, j) != 0 ==>
            slot_off(p, j) != 0 && slot_len(q, j) == slot_len(p, j),
    ensures
        live_prefix(q, n) <= live_prefix(p, n),
    decreases n,
{
    if n > 0 {
        lemma_live_subset(p, q, n - 1);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. delete is one write_u16 plus a proof of the two parts of wf_d that change: its forall (an
    assert forall, R3) and its live-bytes bound (lemma_live_subset, an induction like R2).
    compact is W2's shape (R6): a loop whose invariant is the spec fn inv and whose body is
    step; the end is lemma_finish on a snapshot (R5). The two live lemmas are inductions on the
    last slot (R1, R2).
H2. inv: wf_d(p), q.len() == PAGE, the cursor equation with live_prefix(p, i), the cursor
    bounds, the untouched bytes (header and [HDR + 4 * i, cur)), and placed(p, q, i, cur). In
    step the R1 lemma at i + 1 gives the room for the record (W2); then copy, write the slot's
    off, `=~=` the record bytes (R4), and carry placed across with lemma_placed_frame (W1) and
    lemma_placed_extend. lemma_finish: frame, the wf_d forall, lemma_live_subset, the disjoint
    forall over pairs (R7, fired with assert(below(q, k, j))), the per-slot forall; the single-
    index foralls are fired with assert(moved(…)). lemma_placed_frame: two assert foralls, one
    per conjunct of placed.
H3. inv body:
      &&& wf_d(p) &&& q.len() == PAGE &&& cur == PAGE - live_prefix(p, i)
      &&& HDR + 4 * nslots(p) <= cur <= PAGE
      &&& forall|k: int| (0 <= k < HDR || HDR + 4 * i <= k < cur) ==> q[k] == p[k]
      &&& placed(p, q, i, cur)
    delete, after the write:
      assert forall|j: int| 0 <= j < nslots(p@) && #[trigger] slot_off(p@, j) != 0 implies
          free_end(p@) <= slot_off(p@, j) && slot_off(p@, j) + slot_len(p@, j) <= PAGE by {
          assert(slot_off(old(p)@, j) != 0);
      }
      proof { lemma_live_subset(old(p)@, p@, nslots(p@)); }
    step, live branch: the proof block holds lemma_placed_frame(p@, old(q)@, q@, i as int,
      cur as int); assert(q@.subrange(start as int, start + len) =~=
      p@.subrange(off as int, off + len)); lemma_placed_extend(p@, q@, i as int, start as int,
      cur as int);
    lemma_finish, the disjoint block:
      assert forall|j: int, k: int| 0 <= j < k < n && #[trigger] slot_off(q, j) != 0
          && #[trigger] slot_off(q, k) != 0 implies
              slot_off(q, j) + slot_len(q, j) <= slot_off(q, k)
              || slot_off(q, k) + slot_len(q, k) <= slot_off(q, j) by {
          assert(below(q, k, j));
      }
    lemma_placed_frame, second block: assert forall|j: int, k: int| 0 <= j < k < i &&
      slot_off(p, j) != 0 && slot_off(p, k) != 0 implies #[trigger] below(q, k, j) by
      { assert(below(q0, k, j)); }
    lemma_live_prefix_le: if k < n { lemma_live_prefix_le(p, k, n - 1); }
    lemma_live_subset: if n > 0 { lemma_live_subset(p, q, n - 1); }
*/
