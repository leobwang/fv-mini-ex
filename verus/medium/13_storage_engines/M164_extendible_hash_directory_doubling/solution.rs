// M164 | Directory doubling in extendible hashing | 15-20 min | extendible hashing, by (bit_vector) with variable shifts, u32 mask casts, assert forall over all hashes, clone + append loop
// GOAL
//   Extendible hashing keeps a directory dir: 2^d slots, each holding a bucket id. d is the
//   global depth; d < 8 in this topic. A key whose u32 hash is h goes to slot h & mask(d), the
//   low d bits of h: `&` is bitwise AND, `1u32 << d` is 2^d, and mask(d) = 2^d - 1 is written
//   ((1u32 << d) - 1) as u32. bucket(dir, d, h) = dir[h & mask(d)] is the bucket id h reaches.
//   When a full bucket must split but its keys all agree on their low d bits (only one slot
//   points to it), the directory doubles first: d becomes d + 1 and no bucket moves. Return the
//   doubled directory r, with 2^(d+1) slots, in which every hash h reaches the same bucket id as
//   before. The spec requires d < 7 so that the new depth d + 1 still satisfies d < 8.
//
// GUIDE
//   Entries R1–R4 and the worked combination W1: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn mask(d: u32) -> u32 {
    ((1u32 << d) - 1) as u32
}

spec fn bucket(dir: Seq<u32>, d: u32, h: u32) -> u32 {
    dir[(h & mask(d)) as int]
}
// END SPEC

/* SKELETON · double
  1. r starts as a copy of dir (`clone`). One loop, for j in 0..dir.len(), appends dir's slots
     a second time with r.push(dir[j]). One invariant, of the shape r@ == dir@ + …:
       the copy, then the slots appended so far                                              R4
     After the loop r is dir followed by dir again.
  2. The length. r.len() == 2 * dir.len() is known, but that 1 << (d + 1) is 2 * (1 << d) is a
     bit fact: one bit_vector assert, with the bound on d as its requires.                   R1
  3. Every hash. assert forall|h: u32| <the second postcondition> by { … }, and inside it one
     bit_vector assert about h (R1) with two parts:                                          R3
       a range part: which half of r the old slot h & mask(d) indexes, and
       a link part: what the new slot h & mask((d + 1) as u32) is, in terms of the old slot.
     Write the mask(…) calls inside the assert, not names bound by let (R2). The ordinary
     solver then reads both slots out of the step 1 fact by itself.
  Checkpoints. Without step 2: "postcondition not satisfied" on
  `r.len() == 1u32 << ((d + 1) as u32)`, with `spec_vec_len(r) == 1 << clip(u32, old(d) + 1) ✘`
  in the tree. Without the bit_vector assert inside step 3: "assertion failed" at the
  `assert forall` line; without the whole step 3: "postcondition not satisfied" on the forall
  clause. With the link part but not the range part: "assertion failed" at the
  `assert forall` line. Without `requires d < 7` on a bit_vector assert, or with a let name
  in place of a mask(…) call: "bitvector assertion not satisfied" on that assert. Without the
  R4 invariant: "postcondition not satisfied" on the length clause and "assertion failed" at
  the `assert forall` line.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn double(dir: &Vec<u32>, d: u32) -> (r: Vec<u32>)
    requires
        d < 7,
        dir.len() == 1u32 << d,
    ensures
        r.len() == 1u32 << ((d + 1) as u32),
        forall|h: u32| bucket(r@, (d + 1) as u32, h) == bucket(dir@, d, h),
// END SPEC
{
    let mut r = dir.clone();
    for j in 0..dir.len()
        invariant
            r@ == dir@ + dir@.subrange(0, j as int),
    {
        r.push(dir[j]);
    }
    // WHY: the solver knows r.len() == 2 * dir.len(), but << means nothing to it outside
    // by (bit_vector), so the length needs this bit fact.
    assert((1u32 << ((d + 1) as u32)) == 2 * (1u32 << d)) by (bit_vector) requires d < 7;
    assert forall|h: u32| bucket(r@, (d + 1) as u32, h) == bucket(dir@, d, h) by {
        // WHY: the mask(…) calls are written out: a name bound by let would be an unknown u32
        // to the bit-vector solver.
        assert((h & mask(d)) < (1u32 << d) && ((h & mask((d + 1) as u32)) == (h & mask(d))
            || (h & mask((d + 1) as u32)) == (h & mask(d)) + (1u32 << d))) by (bit_vector)
            requires d < 7;
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The doubled directory is dir followed by dir again (R4). What is left is two bit facts: one
    for the length, one for every hash (R1, R3, as in W1).
H2. Length: 1 << (d + 1) == 2 * (1 << d), by bit_vector with requires d < 7 (R1). Every hash:
    inside an assert forall (R3), the old slot is below 2^d and the new slot is the old slot or
    the old slot + 2^d. Write mask(d) and mask((d + 1) as u32) in the assert itself (R2).
H3. invariant r@ == dir@ + dir@.subrange(0, j as int),
    inside the assert forall:
        assert((h & mask(d)) < (1u32 << d) && ((h & mask((d + 1) as u32)) == (h & mask(d))
            || (h & mask((d + 1) as u32)) == (h & mask(d)) + (1u32 << d))) by (bit_vector)
            requires d < 7;
*/
