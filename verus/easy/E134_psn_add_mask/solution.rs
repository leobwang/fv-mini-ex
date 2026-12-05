// E134 | PSN addition by masking | 2-3 min | add (spec wrapping add), & mask as % 2^24, by (bit_vector), 24-bit PSN (IB RC)
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC transport only; this problem is the 24-bit PSN
//   (packet sequence number) alone. A PSN is kept in a 32-bit register, and PSN arithmetic is
//   mod 2^24 (0x100_0000): the frozen psn_add(p, k) is the PSN k packets after PSN p. A NIC
//   computes it as a 32-bit add, then keeps the low 24 bits with the mask 0xFF_FFFF = 2^24 - 1
//   (Linux's soft-RoCE driver rxe masks with BTH_PSN_MASK = 0xFFFFFF). add(p, k) is that 32-bit
//   add in spec code: the sum p + k reduced mod 2^32. Prove that for 24-bit p and k the masked
//   sum, read as an int, is psn_add(p, k).
//
// GUIDE
//   Entries R1–R2 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_psn_add_hw
  1. The bit fact, for the bit-vector solver: about the u32 value add(p, k) itself, keeping its
     low 24 bits (& 0xFF_FFFF) is its remainder mod 2^24. One bit_vector assert.             R2
  2. The arithmetic, for the ordinary solver, with nothing to write: from the requires
     (p, k < 2^24) it knows the 32-bit add does not wrap, add(p, k) == p + k, and with step 1
     and psn_add unfolded that is the postcondition.                                         R1
  Checkpoints. Without step 1: "postcondition not satisfied", and the note under it shows
  add(p, k) as clip(u32, old(p) + old(k)). Step 1 as a plain assert (without by (bit_vector)):
  "assertion failed" on it. Step 1 written about p + k instead of add(p, k): "no method named
  `spec_bitand` found for struct `vstd::prelude::int`" (p + k is an int, which has no &).
*/
// BEGIN SPEC
spec fn psn_add(p: int, k: int) -> int {
    (p + k) % 0x100_0000
}

proof fn lemma_psn_add_hw(p: u32, k: u32)
    requires
        p < 0x100_0000,
        k < 0x100_0000,
    ensures
        (add(p, k) & 0xFF_FFFF) as int == psn_add(p as int, k as int),
// END SPEC
{
    assert(add(p, k) & 0xFF_FFFF == add(p, k) % 0x100_0000) by (bit_vector);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The ordinary solver knows what add computes (R1) but not what & 0xFF_FFFF does. Split the
    work as W1 does: the bit fact to the bit-vector solver, the rest to the ordinary solver.
H2. One bit_vector assert about the u32 value add(p, k): masking with 2^24 - 1 is the remainder
    mod 2^24 (R2). The requires give add(p, k) == p + k by themselves (R1).
H3. assert(add(p, k) & 0xFF_FFFF == add(p, k) % 0x100_0000) by (bit_vector);
*/
