// M158 | Insert a record into a slotted page | 15-20 min | slotted page layout, le16 encode, frame clause, in-place copy loop, old() in a loop invariant, assert forall
// GOAL
//   A slotted page p is PAGE = 128 bytes; le16(p, k) = p[k] + 256 * p[k + 1] reads a little-endian
//   u16. Header: nslots = le16(p, 0) is the number of slots, free_end = le16(p, 2) is where the
//   record area starts. Slot i sits at HDR + 4 * i (HDR = 4) and holds off = le16 there and
//   len = le16 two bytes later: record i is the bytes p[off .. off + len). wf(p): the slot
//   directory ends at or below free_end <= PAGE, and every slot's record lies in [free_end, PAGE).
//   Insert record rec (it fits, with room for one more 4-byte slot) and return its slot number
//   s = the old nslots: the new page is wf, has one more slot, its free_end is exactly rec.len()
//   lower (the record takes rec.len() bytes of free space and its slot 4 more, no extra), slot s
//   holds rec, and every old slot keeps its (off, len) and its record bytes. p is a `&mut`
//   parameter: old(p) is the page when insert is called, final(p) the page when it returns (as
//   in E116). A frame clause is an ensures that says which bytes a write leaves unchanged.
//
// GUIDE
//   Entries R1–R5 and the worked combination W1: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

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

spec fn wf(p: Seq<u8>) -> bool {
    &&& p.len() == PAGE
    &&& HDR + 4 * nslots(p) <= free_end(p) <= PAGE
    &&& forall|i: int| 0 <= i < nslots(p) ==>
            free_end(p) <= #[trigger] slot_off(p, i) && slot_off(p, i) + slot_len(p, i) <= PAGE
}
// END SPEC

// The le16 writer from E116 (outside the spec: yours to write).
fn write_u16(p: &mut Vec<u8>, off: usize, x: u16)
    requires
        off + 1 < old(p).len(),
    ensures
        final(p).len() == old(p).len(),
        le16(final(p)@, off as int) == x,
        // WHY: without this frame clause, insert knows nothing about p after a call.
        forall|i: int| 0 <= i < old(p).len() && i != off && i != off + 1 ==> final(p)[i] == old(p)[i],
{
    p.set(off, (x % 256) as u8);
    p.set(off + 1, (x / 256) as u8);
}

/* SKELETON · insert
  0. Outside the spec, add a writer for one le16 field: E116's write_u16(p, off, x), with its
     frame clause in the ensures. It verifies with no steps. (Eight p.set calls inline also
     work, but the helper keeps insert short.)                                           R1 R2
  1. Decode n = nslots and fe = free_end from the header (M157's decode). With len = rec.len(),
     the record goes into [start, fe) where start = fe - len: just below the old records.
  2. One loop, for j in 0..len, that writes rec[j] at start + j with p.set. Invariants:
       p.len() == PAGE                  restated: the loop forgets everything before it       R3
       rec.len() == len                 restated, so rec[j] is in range                       R3
       start + len == fe <= PAGE        restated, so p[start + j] is in range                 R3
       the bytes written so far are rec's:   forall|k: int| 0 <= k < j ==> p[start + k] == …  R3
       every other byte is unchanged:  forall|k: int| 0 <= k < PAGE && !(…) ==> p[k] == old(p)[k]
                                        (… is "k lies in the part written so far")            R4
  3. Write slot n's entry (off = start at HDR + 4 * n, len two bytes later), then
     nslots = n + 1, then free_end = start: four le16 writes. free_end = start is what the
     ensures `free_end(final(p)@) == free_end(old(p)@) - rec.len()` asks for.             R2
  4. The forall inside wf(final(p)@) is the one goal that needs you. Prove it with
     assert forall|i: int| 0 <= i < nslots(p@) implies free_end(p@) <= #[trigger] slot_off(p@, i)
         && … by { … }
     and inside the block split on i < n: an old slot fires the old wf's forall with an assert
     that mentions slot_off(old(p)@, i); the new slot i == n needs nothing.               R5 W1
  5. Return n as u16. The rest of the ensures (nslots, free_end, slot s's bytes, the old
     slots' entries and bytes) then holds with no further step.
  Checkpoints. Without the step-4 assert inside the `by` block: "assertion failed" at the
  assert forall. Without the R4 frame invariant: "postcondition not satisfied" on the old
  slots' clause (forall|i: int| 0 <= i < nslots(old(p)@) ==> …), and "assertion failed" at the
  assert forall. Without the R3 written-bytes invariant: "postcondition not satisfied" on
  `final(p)@.subrange(…) == rec@`. Without `start + len == fe <= PAGE`: "precondition not
  satisfied" and "possible arithmetic underflow/overflow" at p.set(start + j, rec[j]), plus
  "note: recommendation not met" at p[start + k] in the R3 invariant. Without `p.len() == PAGE`:
  "invariant not satisfied at end of loop body" on the R3 invariant and "precondition not
  satisfied" at p.set and at the first two write_u16 calls, plus "note: recommendation not met"
  at the two subranges of the ensures. Without write_u16's frame clause: "postcondition not satisfied"
  on wf(final(p)@) and "assertion failed" at the assert forall, plus "note: recommendation not
  met" at slot s's subrange. Without the free_end write: "postcondition not satisfied" on
  free_end(final(p)@) == free_end(old(p)@) - rec.len() and "assertion failed" at the assert
  forall; writing free_end = d + 4 instead (giving the whole gap away) fails that same
  postcondition. Every checkpoint but the R4 one also prints "note: recommendation
  not met" at old(p)[k] in the R4 invariant: a note, not an error (the loop forgets
  wf(old(p)@), so old(p).len() == PAGE is unknown there).
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn insert(p: &mut Vec<u8>, rec: &Vec<u8>) -> (s: u16)
    requires
        wf(old(p)@),
        1 <= rec.len(),
        rec.len() + 4 <= free_end(old(p)@) - (HDR + 4 * nslots(old(p)@)),
    ensures
        wf(final(p)@),
        s == nslots(old(p)@),
        nslots(final(p)@) == nslots(old(p)@) + 1,
        free_end(final(p)@) == free_end(old(p)@) - rec.len(),
        slot_len(final(p)@, s as int) == rec.len(),
        final(p)@.subrange(slot_off(final(p)@, s as int), slot_off(final(p)@, s as int) + rec.len()) == rec@,
        forall|i: int| 0 <= i < nslots(old(p)@) ==> {
            &&& #[trigger] slot_off(final(p)@, i) == slot_off(old(p)@, i)
            &&& slot_len(final(p)@, i) == slot_len(old(p)@, i)
            &&& final(p)@.subrange(slot_off(final(p)@, i), slot_off(final(p)@, i) + slot_len(final(p)@, i))
                    == old(p)@.subrange(slot_off(old(p)@, i), slot_off(old(p)@, i) + slot_len(old(p)@, i))
        },
// END SPEC
{
    let n = p[0] as usize + 256 * (p[1] as usize);
    let fe = p[2] as usize + 256 * (p[3] as usize);
    let len = rec.len();
    let start = fe - len;
    for j in 0..len
        invariant
            p.len() == PAGE,
            rec.len() == len,
            start + len == fe <= PAGE,
            forall|k: int| 0 <= k < j ==> p[start + k] == rec[k],
            // WHY: the loop forgets everything about p that this invariant does not state.
            forall|k: int| 0 <= k < PAGE && !(start <= k < start + j) ==> p[k] == old(p)[k],
    {
        p.set(start + j, rec[j]);
    }
    let d = HDR + 4 * n;
    write_u16(p, d, start as u16);
    write_u16(p, d + 2, len as u16);
    write_u16(p, 0, (n + 1) as u16);
    write_u16(p, 2, start as u16);
    assert forall|i: int| 0 <= i < nslots(p@) implies free_end(p@) <= #[trigger] slot_off(p@, i)
        && slot_off(p@, i) + slot_len(p@, i) <= PAGE by {
        if i < n {
            // WHY: the old wf's forall fires only on the term slot_off(old(p)@, i).
            assert(free_end(old(p)@) <= slot_off(old(p)@, i));
        }
    }
    n as u16
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Copy rec into [fe - len, fe) with a p.set loop (R3), then write slot n, nslots and
    free_end = fe - len with E116's write_u16 (R1, R2). Only wf's forall needs a proof of yours
    (R5, W1).
H2. The loop needs two foralls: the bytes written so far equal rec's (R3), and every other byte
    equals old(p)'s (R4); restate p.len(), rec.len() and start + len == fe <= PAGE too. For wf,
    `assert forall` over the new slots; an old slot i < n fires the old wf at i (R5), as in W1.
H3. invariant p.len() == PAGE, rec.len() == len, start + len == fe <= PAGE,
        forall|k: int| 0 <= k < j ==> p[start + k] == rec[k],
        forall|k: int| 0 <= k < PAGE && !(start <= k < start + j) ==> p[k] == old(p)[k],
    after the four writes:
        assert forall|i: int| 0 <= i < nslots(p@) implies free_end(p@) <= #[trigger] slot_off(p@, i)
            && slot_off(p@, i) + slot_len(p@, i) <= PAGE by {
            if i < n { assert(free_end(old(p)@) <= slot_off(old(p)@, i)); }
        }
*/
