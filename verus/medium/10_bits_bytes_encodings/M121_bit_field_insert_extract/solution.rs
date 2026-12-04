// M121 | Register bit fields | 10-15 min | bit(x, i), variable-width masks, bit_vector with requires, sub, shift goals
// GOAL
//   A device register is a u64 word x, and bit(x, i) is its bit i (bit 0 is the least significant).
//   A field is the w bits off, off+1, …, off+w-1, with 1 <= w < 64 and off + w <= 64 (w == 64 is
//   excluded: 1u64 << 64 is not a valid shift). insert_field writes v (v < 2^w, so it fits) into
//   the field and keeps every other bit of x; extract_field reads the field back as a number < 2^w.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn bit(x: u64, i: u64) -> bool {
    (x >> i) & 1 == 1
}
// END SPEC

/* SKELETON · insert_field
  1. The field mask m: ones exactly in bits off .. off+w-1. Take the low mask (1 << w) - 1 (ones
     in bits 0 .. w-1) and shift it up by off. Each exec shift needs its amount below 64 (R1): the
     requires give w < 64, and off < 64 follows from off + w <= 64 with 1 <= w (the verifier
     finds that by itself). The `- 1` needs 1 << w >= 1 (R2): here the requires
     v < (1u64 << w) already gives it, so no assert is needed.
  2. The result: clear the field of x (and with the complement !m), then or in v shifted up by off.
  3. One bit_vector assert whose formula is the postcondition, all 64 bits under one forall (R5).
     Its requires restate what the bit-vector solver cannot see (R3):
       the definition of r                            what the `let` computed                 R3
       the definition of m: the `- 1` becomes         spec `(1u64 << w) - 1` is an int, but   R4
         sub, the `<< off` stays as it is             `<<` on a u64 is still a u64
       the bound on v                                 keeps v's bits inside the field         W1
  Checkpoints. Without the bit_vector assert: "postcondition not satisfied" on the ensures.
  Without any one of its three requires: "bitvector assertion not satisfied".
*/
// BEGIN SPEC
fn insert_field(x: u64, v: u64, off: u64, w: u64) -> (r: u64)
    requires
        1 <= w < 64,
        off + w <= 64,
        v < (1u64 << w),
    ensures
        forall|j: u64| j < 64 ==> bit(r, j) == if off <= j && j < off + w { bit(v, (j - off) as u64) } else { bit(x, j) },
// END SPEC
{
    let m: u64 = ((1u64 << w) - 1) << off;
    let r = (x & !m) | (v << off);
    assert(forall|j: u64| j < 64 ==> bit(r, j) == if off <= j && j < off + w { bit(v, (j - off) as u64) } else { bit(x, j) }) by (bit_vector)
        requires
            r == (x & !m) | (v << off),
            m == sub(1u64 << w, 1) << off,
            v < (1u64 << w),
            ;
    r
}

/* SKELETON · extract_field
  1. The low mask (1 << w) - 1 again. This time nothing gives 1 << w >= 1, so its `- 1` needs a
     bit_vector assert first (R2).
  2. The result: shift x down by off, then keep the low w bits (W2).
  3. One bit_vector assert of both postconditions together, `r < … && forall …` (R5). Its three
     requires (R3):
       the definition of r, mask with sub             no separate m: the mask is inline       R4
       w < 64                                         the bit-vector 1 << 64 is 0             R2
       off + w <= 64                                  keeps j + off below 64 for j < w        W2
  Checkpoints. Without the R2 assert: "possible arithmetic underflow/overflow" on
  `(1u64 << w) - 1`. Without the bit_vector assert of step 3: "postcondition not satisfied" on
  both ensures clauses. Without any one of its three requires: "bitvector assertion not
  satisfied".
*/
// BEGIN SPEC
fn extract_field(x: u64, off: u64, w: u64) -> (r: u64)
    requires
        1 <= w < 64,
        off + w <= 64,
    ensures
        r < (1u64 << w),
        forall|j: u64| j < w ==> bit(r, j) == bit(x, (j + off) as u64),
// END SPEC
{
    // WHY: nothing in the requires gives 1 << w >= 1, so the `- 1` below would be an underflow.
    assert(1u64 << w >= 1) by (bit_vector) requires w < 64;
    let r = (x >> off) & ((1u64 << w) - 1);
    assert(r < (1u64 << w) && forall|j: u64| j < w ==> bit(r, j) == bit(x, (j + off) as u64)) by (bit_vector)
        requires
            r == (x >> off) & sub(1u64 << w, 1),
            w < 64,
            off + w <= 64,
            ;
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A field mask is the low mask (1 << w) - 1 of W2 moved up by off. Insert clears the field and
    ors in v << off (W1); extract shifts x down by off and keeps the low w bits (W2). Each
    function then needs ONE bit_vector assert of its postcondition (R5).
H2. The bit-vector solver sees only the assert's own requires (R3): restate the `let` definitions,
    writing the exec mask (1u64 << w) - 1 as sub(1u64 << w, 1) (R4), plus what it needs from the
    function's requires: v < (1u64 << w) for insert, w < 64 and off + w <= 64 for extract.
    Extract also needs R2's assert before its `- 1`.
H3. insert:  let m: u64 = ((1u64 << w) - 1) << off;  let r = (x & !m) | (v << off);
             bit_vector requires: r == (x & !m) | (v << off), m == sub(1u64 << w, 1) << off,
             v < (1u64 << w),
    extract: assert(1u64 << w >= 1) by (bit_vector) requires w < 64;
             let r = (x >> off) & ((1u64 << w) - 1);
             bit_vector requires: r == (x >> off) & sub(1u64 << w, 1), w < 64, off + w <= 64,
*/
