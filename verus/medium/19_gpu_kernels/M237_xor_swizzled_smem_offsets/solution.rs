// M237 | XOR-swizzled shared-memory tile | 15-20 min | by (bit_vector) with requires for XOR facts (bound, cancellation, distinct keys), bridging % 8 and & 7, bit facts combined with linear / and % by a literal
// GOAL
//   Model: shared memory as in the CUDA C++ Programming Guide (compute capability 5.x and later):
//   32 banks of 4-byte words, so one 128-byte row covers each bank once, and the 16-byte chunk
//   number g (0 <= g < 8) of a row covers the 4 banks 4g .. 4g + 3. A tile stores rows of
//   128 bytes, each 8 chunks of 16 bytes. Byte w (w < 16) of logical chunk c (c < 8) in row r is
//   stored at the XOR-swizzled byte offset swz_off(r, c, w) = r * 128 + (c ^ (r % 8)) * 16 + w,
//   where ^ is bitwise XOR on u32: row r moves its chunk c to the physical chunk c ^ (r % 8)
//   (CuTe's Swizzle<3,4,3>). Offsets count from the tile base, which is 128-byte aligned, so
//   bank_group(o) = (o / 16) % 8 is the hardware 4-bank group of byte offset o. A bank conflict:
//   lanes of one request that touch different words of the same bank are served one after
//   another. Lanes whose 16-byte chunks lie in different bank groups use disjoint banks, so they
//   never conflict.
//   Prove: (1) lemma_in_tile: a tile of `rows` rows (r < rows) holds every offset;
//   (2) lemma_injective: different (r, c, w) give different offsets; (3) lemma_bank_group: every
//   byte of chunk c in row r lies in bank group c ^ (r % 8); (4) lemma_spread: chunk c of two
//   different rows of one aligned 8-row group (same r / 8) lies in different bank groups, so an
//   ldmatrix phase (8 lanes, each reading one 16-byte row chunk, here chunk c of 8 such rows) has
//   no bank conflict; (5) swizzle: compute the offset in u32 for a tile of 64 rows as a kernel
//   does, with the mask r & 7 in place of r % 8. The checker accepts r % 8 too, but then the
//   bridge R4 is skipped: write the mask, the kernel idiom this part practices.
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W3, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// MODELS: CuTe include/cute/swizzle.hpp: Swizzle<3,4,3>::apply: return offset ^ shiftr(offset & yyy_msk{}, msk_sft{});
pub open spec fn swz_off(r: u32, c: u32, w: u32) -> int {
    r * 128 + (c ^ (r % 8)) * 16 + w
}

// MODELS: CUDA C++ Programming Guide, Shared Memory (5.x+): successive 32-bit words map to successive banks, 32 banks.
pub open spec fn bank_group(o: int) -> int {
    (o / 16) % 8
}
// END SPEC

/* SKELETON · lemma_in_tile
  swz_off unfolds by itself, and r * 128 and x * 16 are products with a literal, so the goal is
  linear once the physical chunk x = c ^ (r % 8) is known to be below 8 (then x * 16 + w <= 127,
  and r * 128 + 127 < (r + 1) * 128 <= rows * 128).
  1. The ordinary solver knows no bound on an XOR. A bit-vector fact gives it. That solver sees
     only the assert's own requires, so put there what it needs.                               R1
  Checkpoints. Empty body: "postcondition not satisfied" on 0 <= swz_off(r, c, w) < rows * 128.
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
proof fn lemma_in_tile(r: u32, c: u32, w: u32, rows: int)
    requires
        r < rows,
        c < 8,
        w < 16,
    ensures
        0 <= swz_off(r, c, w) < rows * 128,
// END SPEC
{
    assert(c ^ (r % 8) < 8) by (bit_vector) requires c < 8;
}

/* SKELETON · lemma_injective
  Read each offset back by its digits: o = r * 128 + (x * 16 + w), and when the physical chunk x
  is below 8 the part in brackets is below 128, so r = o / 128 and x, w are the digits of the
  rest. Division by a literal is automatic, so all of this is linear once x is bounded.
  1. Bound both physical chunks, one bit-vector fact per side. Then r1 == r2, w1 == w2 and
     equal physical chunks follow by themselves (W1 reads digits the same way).             R1 W1
  2. Cancel the key: equal physical chunks c1 ^ (r1 % 8) == c2 ^ (r2 % 8) with r1 == r2 mean
     c1 == c2. The bit-vector solver needs every fact it uses in its requires, r1 == r2
     included.                                                                                   R2
  Checkpoints. Without step 2: "postcondition not satisfied" on c1 == c2. Without either bound
  of step 1: "requires not satisfied" on step 2's assert (its requires is a goal at that point,
  and the digits are not known without the bounds).
*/
// BEGIN SPEC
proof fn lemma_injective(r1: u32, c1: u32, w1: u32, r2: u32, c2: u32, w2: u32)
    requires
        c1 < 8,
        w1 < 16,
        c2 < 8,
        w2 < 16,
        swz_off(r1, c1, w1) == swz_off(r2, c2, w2),
    ensures
        r1 == r2,
        c1 == c2,
        w1 == w2,
// END SPEC
{
    assert(c1 ^ (r1 % 8) < 8) by (bit_vector) requires c1 < 8;
    assert(c2 ^ (r2 % 8) < 8) by (bit_vector) requires c2 < 8;
    // WHY: the bit-vector solver sees only its requires, so r1 == r2 must be there too.
    assert(c1 == c2) by (bit_vector) requires r1 == r2, c1 ^ (r1 % 8) == c2 ^ (r2 % 8);
}

/* SKELETON · lemma_bank_group
  o / 16 drops the byte w (w < 16) and leaves r * 8 + x; then % 8 keeps the digit
  x = c ^ (r % 8), as long as x < 8. Both divisions are by a literal.
  1. The same bound on the physical chunk as in lemma_in_tile.                                 R1
  Checkpoints. Empty body: "postcondition not satisfied" on
  bank_group(swz_off(r, c, w)) == c ^ (r % 8).
*/
// BEGIN SPEC
proof fn lemma_bank_group(r: u32, c: u32, w: u32)
    requires
        c < 8,
        w < 16,
    ensures
        bank_group(swz_off(r, c, w)) == c ^ (r % 8),
// END SPEC
{
    assert(c ^ (r % 8) < 8) by (bit_vector) requires c < 8;
}

/* SKELETON · lemma_spread
  1. Each row's bank group is its physical chunk: lemma_bank_group, once per row.              W2
  2. The two keys differ: r1 % 8 != r2 % 8 follows by itself from r1 != r2 and r1 / 8 == r2 / 8
     (by a literal). One bit-vector fact turns that into different physical chunks: one chunk
     XORed with two different keys.                                                             R3
  Checkpoints. Without either call of step 1, or without step 2: "postcondition not satisfied"
  on the ensures. Bounding both rows' chunks here (R1 twice) instead of calling the lemma makes
  the verifier run out of resources ("Resource limit (rlimit) exceeded"): keep one row per call.
*/
// BEGIN SPEC
proof fn lemma_spread(r1: u32, r2: u32, c: u32, w1: u32, w2: u32)
    requires
        c < 8,
        w1 < 16,
        w2 < 16,
        r1 != r2,
        r1 / 8 == r2 / 8,
    ensures
        bank_group(swz_off(r1, c, w1)) != bank_group(swz_off(r2, c, w2)),
// END SPEC
{
    // WHY: one row per call; both rows' bounds in one context exceed the resource limit.
    lemma_bank_group(r1, c, w1);
    lemma_bank_group(r2, c, w2);
    assert(c ^ (r1 % 8) != c ^ (r2 % 8)) by (bit_vector) requires r1 % 8 != r2 % 8;
}

/* SKELETON · swizzle
  1. Return r * 128 + (c ^ (r & 7)) * 16 + w, computed in u32 as the kernel does (with r % 8
     in the code it also verifies and step 3 goes away; the mask is the point of this part).
  2. Bound the XOR as the code writes it (with the mask r & 7), or (c ^ (r & 7)) * 16 may
     overflow as far as the verifier knows.                                                     R5
  3. Bridge the mask to the spec's remainder: r & 7 is r % 8.                                   R4
  Checkpoints. Without step 2: "possible arithmetic underflow/overflow" on the returned
  expression. Without step 3: "postcondition not satisfied" on o as int == swz_off(r, c, w).
*/
// BEGIN SPEC
// MODELS: Triton swizzled shared layout (vec = 8 halves = 16 bytes, perPhase = 1, maxPhase = 8):
// phase = (row / perPhase) % maxPhase; colOffSwizzled = ((col / vec) ^ phase) * vec;
fn swizzle(r: u32, c: u32, w: u32) -> (o: u32)
    requires
        r < 64,
        c < 8,
        w < 16,
    ensures
        o as int == swz_off(r, c, w),
// END SPEC
{
    assert(r & 7 == r % 8) by (bit_vector);
    assert(c ^ (r & 7) < 8) by (bit_vector) requires c < 8;
    r * 128 + (c ^ (r & 7)) * 16 + w
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each part is one or two bit-vector facts about the XOR, then linear arithmetic with / and %
    by a literal, which the verifier does by itself. (1) and (3): bound the physical chunk (R1).
    (2): bound both chunks, then cancel the key (R1, R2). (4): lemma_bank_group per row, then
    different keys give different chunks (W2, R3). (5): bound and bridge (R5, R4, W3).
H2. The bit-vector solver sees only its assert's requires (R1 probes): carry c < 8 into the
    bound, r1 == r2 into the cancellation, r1 % 8 != r2 % 8 into the distinctness. In swizzle,
    state the bound with r & 7, the expression the code computes.
H3. (1), (3) assert(c ^ (r % 8) < 8) by (bit_vector) requires c < 8;
    (2) assert(c1 ^ (r1 % 8) < 8) by (bit_vector) requires c1 < 8;
        assert(c2 ^ (r2 % 8) < 8) by (bit_vector) requires c2 < 8;
        assert(c1 == c2) by (bit_vector) requires r1 == r2, c1 ^ (r1 % 8) == c2 ^ (r2 % 8);
    (4) lemma_bank_group(r1, c, w1); lemma_bank_group(r2, c, w2);
        assert(c ^ (r1 % 8) != c ^ (r2 % 8)) by (bit_vector) requires r1 % 8 != r2 % 8;
    (5) assert(r & 7 == r % 8) by (bit_vector);
        assert(c ^ (r & 7) < 8) by (bit_vector) requires c < 8;
        r * 128 + (c ^ (r & 7)) * 16 + w
*/
