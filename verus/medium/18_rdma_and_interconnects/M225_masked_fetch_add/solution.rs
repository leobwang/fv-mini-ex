// M225 | Masked fetch-and-add on 16-bit fields | 15-20 min | spec fn with >> and &, by (bit_vector) with requires, wrapping_add and bitwise ! ^ & on u64, forall over four fields, exists with a witness, &mut u64 with old/final
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC transport only (operations RDMA WRITE, RDMA READ,
//   SEND and the 8-byte atomics); this problem is the responder executing one masked FETCH_ADD,
//   the mlx5 extended atomic, on its 8-byte target word, after the key and address checks passed.
//   The word holds four independent 16-bit fields: lane(x, k) is field k of x, its bits 16k to
//   16k + 15 (k < 4). masked_fetch_add returns the old word and leaves in every field k the old
//   field k plus field k of add_v, mod 2^16 (0x1_0000): a carry out of a field is dropped and
//   never reaches the next field. mlx5 states this with a field-boundary mask whose set bits are
//   the top bit of each field, H = 0x8000_8000_8000_8000 (bits 15, 31, 47, 63). Two lemmas give
//   the reason for the mask. lemma_lane_isolated: after a masked add, a field where add_v is 0
//   keeps its value, so a client adding only into its own field never changes another client's
//   field. lemma_plain_add_leaks: with a plain 64-bit add (add(x, y), the sum mod 2^64) that
//   fails: there are a word before and an add value add_v with field 1 of add_v equal to 0 whose
//   sum still changes field 1, because a carry crosses bit 15.
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · masked_fetch_add
  1. Read the old word, a = *word: it is the value to return. Write the new word back once, at
     the end.
  2. Compute the new word r from a and add_v with whole-word exec operations (&, !, ^ and
     wrapping_add, no loop). A plain a.wrapping_add(add_v) is wrong: a field's carry runs into
     the next field (R3). Use H: with the top bit of every field cleared in both operands, a
     field's sum stays below 2^16, so no carry leaves the field; afterwards the top bit of each
     field has to be put back, and it depends only on the two old top bits and on the bit the
     sum already holds there. Work out that repair with ^.                                    R3
  3. One bit_vector assert per field, k = 0, 1, 2, 3: lane(r, k) is (lane(a, k) + lane(add_v,
     k)) % 0x1_0000. The bit-vector solver sees nothing but its own `requires`, so they carry
     r's definition (wrapping_add written as in exec code) and H's value if H is a local.  R1 R2
  4. The forall over k < 4 in the ensures then holds by itself: nothing to add.               R4
  Checkpoints. Without the assert for one field (say k = 2): "postcondition not satisfied" on
  the forall clause. An assert without `requires`, or without H's value in them: "bitvector
  assertion not satisfied" on it. With r = a.wrapping_add(add_v) the asserts for k = 1, 2, 3
  each give "bitvector assertion not satisfied" (k = 0 passes: no carry comes into field 0).
  Writing add(a & !h, add_v & !h) in the `requires` instead of the wrapping_add call: "requires
  not satisfied" on it (the solver does not match add with wrapping_add).
*/
// BEGIN SPEC
spec fn lane(x: u64, k: u64) -> u64 {
    (x >> (16 * k) as u64) & 0xFFFF
}

fn masked_fetch_add(word: &mut u64, add_v: u64) -> (old_v: u64)
    ensures
        old_v == *old(word),
        forall|k: u64| k < 4 ==> lane(*final(word), k) == (lane(old_v, k) + lane(add_v, k)) % 0x1_0000,
// END SPEC
{
    let a = *word;
    let h: u64 = 0x8000_8000_8000_8000;
    // WHY: with every field's top bit cleared, a field's sum is below 2^16, so no carry leaves
    // the field; the XOR puts back the top bit, old top bits plus the carry that came into it.
    let r = (a & !h).wrapping_add(add_v & !h) ^ ((a ^ add_v) & h);
    // WHY: the bit-vector solver sees only its own requires: r's definition and h's value.
    assert(lane(r, 0) == (lane(a, 0) + lane(add_v, 0)) % 0x1_0000) by (bit_vector)
        requires r == (a & !h).wrapping_add(add_v & !h) ^ ((a ^ add_v) & h), h == 0x8000_8000_8000_8000u64;
    assert(lane(r, 1) == (lane(a, 1) + lane(add_v, 1)) % 0x1_0000) by (bit_vector)
        requires r == (a & !h).wrapping_add(add_v & !h) ^ ((a ^ add_v) & h), h == 0x8000_8000_8000_8000u64;
    assert(lane(r, 2) == (lane(a, 2) + lane(add_v, 2)) % 0x1_0000) by (bit_vector)
        requires r == (a & !h).wrapping_add(add_v & !h) ^ ((a ^ add_v) & h), h == 0x8000_8000_8000_8000u64;
    assert(lane(r, 3) == (lane(a, 3) + lane(add_v, 3)) % 0x1_0000) by (bit_vector)
        requires r == (a & !h).wrapping_add(add_v & !h) ^ ((a ^ add_v) & h), h == 0x8000_8000_8000_8000u64;
    *word = r;
    a
}

/* SKELETON · lemma_lane_isolated
  1. From the `requires` the solver gets field j of after == (field j of before + 0) % 0x1_0000
     by itself (it instantiates the forall at j). The missing fact is that a field is below 2^16:
     lane(before, j) ends in & 0xFFFF, which means nothing to the ordinary solver. One
     bit_vector assert with the variable j.                                                R1 W2
  Checkpoint. With an empty body: "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn lemma_lane_isolated(before: u64, after: u64, add_v: u64, j: u64)
    requires
        j < 4,
        lane(add_v, j) == 0,
        forall|k: u64| k < 4 ==> lane(after, k) == (lane(before, k) + lane(add_v, k)) % 0x1_0000,
    ensures
        lane(after, j) == lane(before, j),
// END SPEC
{
    // WHY: a field ends in & 0xFFFF, so it is below 2^16, but only the bit-vector solver knows it.
    assert(lane(before, j) < 0x1_0000) by (bit_vector);
}

/* SKELETON · lemma_plain_add_leaks
  1. Pick the witness: a word before and an add value add_v with field 1 of add_v equal to 0,
     where add(before, add_v) still carries out of field 0 into field 1 (R3's carry).         R3
  2. The verifier does not search for a witness (R5): state the body of the exists at your two
     values in one assert by (bit_vector). Every conjunct is needed, lane(add_v, 1) == 0 too: to
     the ordinary solver lane of a literal is unknown (R1). The assert also holds the exists's
     #[trigger] term, lane(add(before, add_v), 1), at the witness.                            R5
  Checkpoints. With an empty body: "postcondition not satisfied" on the exists. Asserting only
  the inequality lane(add(..), 1) != lane(.., 1) by (bit_vector), without lane(add_v, 1) == 0:
  the same error. A witness without a carry (before = 0): "bitvector assertion not satisfied"
  on the assert.
*/
// BEGIN SPEC
proof fn lemma_plain_add_leaks()
    ensures
        exists|before: u64, add_v: u64|
            lane(add_v, 1) == 0 && #[trigger] lane(add(before, add_v), 1) != lane(before, 1),
// END SPEC
{
    // WHY: field 0 of 0xFFFF is all ones, so + 1 carries into field 1 (0 becomes 1); add_v = 1
    // has field 1 equal to 0. Stating the whole body at the witness also puts the trigger term
    // in the context, so the exists is proved.
    assert(lane(1, 1) == 0 && lane(add(0xFFFF, 1), 1) != lane(0xFFFF, 1)) by (bit_vector);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two jobs, two solvers: whole-word bit operations compute all four fields at once (R3, W1),
    and one bit_vector assert per field, with r's definition in its `requires`, proves it (R2,
    R4). lemma_lane_isolated is R1's bound, used as in W2. lemma_plain_add_leaks is R5 at a
    witness that carries (R3).
H2. Clear the top bits, add, repair the top bits: s = (a & !h).wrapping_add(add_v & !h) has the
    right low 15 bits in every field, and the right top bit of a field is the XOR of a's top bit,
    add_v's top bit and the carry that s already holds there. Then four asserts, k = 0..3, each
    `by (bit_vector) requires r == …, h == 0x8000_8000_8000_8000u64;`. For the leak, field 0 of
    before all ones and add_v = 1.
H3. let r = (a & !h).wrapping_add(add_v & !h) ^ ((a ^ add_v) & h);
    assert(lane(r, 0) == (lane(a, 0) + lane(add_v, 0)) % 0x1_0000) by (bit_vector)
        requires r == (a & !h).wrapping_add(add_v & !h) ^ ((a ^ add_v) & h), h == 0x8000_8000_8000_8000u64;
    lemma_lane_isolated: assert(lane(before, j) < 0x1_0000) by (bit_vector);
    lemma_plain_add_leaks: assert(lane(1, 1) == 0 && lane(add(0xFFFF, 1), 1) != lane(0xFFFF, 1)) by (bit_vector);
*/
