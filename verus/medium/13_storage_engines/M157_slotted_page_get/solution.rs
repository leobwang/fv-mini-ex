// M157 | Read a record through the slot directory | 8-12 min | slotted page layout, le16 decode, forall trigger assert, loop isolation, subrange copy loop
// GOAL
//   A slotted page p is PAGE = 128 bytes; le16(p, k) = p[k] + 256 * p[k + 1] reads a little-endian
//   u16. Header: nslots = le16(p, 0) is the number of slots, free_end = le16(p, 2) is where the
//   record area starts. Slot i sits at HDR + 4 * i (HDR = 4) and holds off = le16 there and
//   len = le16 two bytes later: record i is the bytes p[off .. off + len). wf(p): the slot
//   directory ends at or below free_end <= PAGE, and every slot's record lies in [free_end, PAGE).
//   Return a copy of record i.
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

/* SKELETON · get
  1. Find slot i's entry: it starts at s = HDR + 4 * (i as usize). The reads p[s] .. p[s + 3] are
     in bounds because i < nslots and wf's header bound give s + 3 < PAGE: no step needed (R2).
  2. Decode off and len, each a little-endian u16, widening every byte to usize first (R1).
  3. Name the slot for the verifier: one assert that mentions slot_off(p@, i as int) fires wf's
     forall at slot i (R3). Then off + len <= PAGE is known.
  4. A new Vec r and one loop, for j in 0..len, that pushes p[off + j]. Invariants:
       off + len <= p.len()                 restated: facts from before the loop are forgotten   R4
       r@ == p@.subrange(off as int, …)     the bytes copied so far                              R5
  5. After the loop, the R5 invariant at j = len is the postcondition: nothing more to add.
  Checkpoints. Without the R3 assert: "invariant not satisfied before loop" on both invariants
  (R4 and R5: without off <= p.len(), subrange(off, off) is not known to be empty).
  Without the R4 invariant: "precondition not satisfied" and "possible arithmetic
  underflow/overflow" at p[off + j]. Without the R5 invariant: "postcondition not satisfied".
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn get(p: &Vec<u8>, i: u16) -> (r: Vec<u8>)
    requires
        wf(p@),
        i < nslots(p@),
    ensures
        r@ == p@.subrange(slot_off(p@, i as int), slot_off(p@, i as int) + slot_len(p@, i as int)),
// END SPEC
{
    let s = HDR + 4 * (i as usize);
    let off = p[s] as usize + 256 * (p[s + 1] as usize);
    let len = p[s + 2] as usize + 256 * (p[s + 3] as usize);
    assert(free_end(p@) <= slot_off(p@, i as int));
    let mut r: Vec<u8> = Vec::new();
    for j in 0..len
        invariant
            off + len <= p.len(),
            r@ == p@.subrange(off as int, off + j),
    {
        r.push(p[off + j]);
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Decode slot i's off and len from its four bytes (R1), then copy p[off .. off + len) into a new
    Vec with a push loop (R5, as in W1).
H2. The loop needs off + len <= p.len(). That is wf's forall at slot i, and it fires only on a line
    that mentions slot_off(p@, i as int) (R3). The loop forgets it, so restate it as an
    invariant (R4).
H3. Before the loop: assert(free_end(p@) <= slot_off(p@, i as int));
    invariant off + len <= p.len(), r@ == p@.subrange(off as int, off + j),
*/
