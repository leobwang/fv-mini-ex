// E029 | Bit tricks as arithmetic | 1-2 min | by (bit_vector)
// GOAL
//   Prove that masking the low bit is % 2 and shifting right by one is / 2.
//
// GUIDE
//   Entry R1 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · bits_are_arith
  1. The ordinary solver does not link & to %: prove the first ensures clause with one
     bit-vector assert.                                                                        R1
  2. The same for the second clause, which links >> to /.                                      R1
  Checkpoints. Without step 1: "postcondition not satisfied" on x & 1 == x % 2. Without step 2:
  "postcondition not satisfied" on x >> 1 == x / 2.
*/
// BEGIN SPEC
proof fn bits_are_arith(x: u64)
    ensures
        x & 1 == x % 2,
        x >> 1 == x / 2,
// END SPEC
{
    assert(x & 1 == x % 2) by (bit_vector);
    assert(x >> 1 == x / 2) by (bit_vector);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The ordinary solver knows almost nothing about &, >>: it does not relate them to %, / (R1).
H2. One bit_vector assert per ensures clause: the bit-vector solver proves each, and afterwards
    it is known for the postcondition (R1).
H3. assert(x & 1 == x % 2) by (bit_vector); assert(x >> 1 == x / 2) by (bit_vector);
*/
