// M154 | Buddy and parent of a block | 15-20 min | vstd shift-is-mul and mask-is-mod lemmas, lemma_pow2_unfold, bit_vector with a variable shift, add()/sub() in bit_vector, XOR and AND-NOT
// GOAL
//   A buddy allocator (as in Linux's page allocator) hands out blocks of frames: block (b, k) is
//   the 2^k frames b, b+1, ..., b + 2^k - 1, for an order k < 10 and a start frame b < 2^32 that
//   is aligned. aligned(b, k) says b % pow2(k) == 0, where pow2(k) is vstd's 2^k (on nat). An
//   aligned order-(k+1) block splits into two order-k halves, and each half is the other's buddy.
//   buddy_of returns the buddy of (b, k), b ^ (1 << k) (^ is bitwise XOR, << shifts left): it is
//   aligned at k, differs from b and does not overlap it, lies above b when b is the lower half
//   (b aligned at k+1) and below it otherwise, and exactly one of the two is the lower half, so
//   buddy_of applied twice gives b back. parent_of returns the start of the order-(k+1) block
//   that holds (b, k), b & !(1 << k) (& is bitwise AND, ! bitwise NOT): aligned at k+1,
//   containing (b, k), and equal to b or to b's buddy, whichever is lower. The spec is in
//   arithmetic (%, pow2) and the code in bits: the proof links the two.
//
// GUIDE
//   Entries R1–R5 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma_pow2_unfold};
use vstd::bits::{lemma_u64_shl_is_mul, lemma_u64_pow2_no_overflow, lemma_u64_low_bits_mask_is_mod};

verus! {

/* SKELETON · buddy_of
  1. Code: m = 1u64 << k, the bit of order k, and r = b ^ m. Then a proof { } block:
  2. Tie m to pow2(k): the no-overflow lemma at k, then the shift lemma at (1u64, k).          R1
  3. pow2(k + 1) == 2 * pow2(k): unfold pow2 at k + 1.                                         R2
  4. The mask lemma at (b, k) turns the `requires` aligned(b, k) into "the k low bits of b are
     0", a fact the bit-vector solver can take. At (b, k + 1) it does the same for "b is the
     lower half". The mask of order k + 1 is 2m - 1: sub(add(m, m), 1u64) in bit_vector.       R3
  5. One bit_vector assert. Its requires are the bit facts it needs, restated: what m and r
     are, k < 10u64, b < 2^32 and b's k low bits. It concludes everything about r in bits: its
     k low bits are 0; its k+1 low bits are 0 exactly when b's are not; r == add(b, m) when b's
     k+1 low bits are 0, and add(r, m) == b otherwise; r < 2^32; and a bound on m.         R4 R5
  6. The mask lemma at (r, k) and at (r, k + 1) turns r's bit facts back into aligned(..).      R3
  Steps 2-4 and 6 are lemma calls: their order is free, as long as the bit_vector assert comes
  after the ones that give its requires. Steps 2-4 are the same in parent_of: a proof fn of
  your own that bundles them is fine.
  Checkpoints. These are the errors Verus reports. When it adds "not all errors may have been
  reported", it stopped at two errors in that function, and the ✘ lines of its tree can mark
  more clauses: those are listed as "tree also ✘".
  Without the no-overflow lemma: "precondition not satisfied" on
  `lemma_u64_shl_is_mul(1u64, k);`, and "requires not satisfied" on `b & sub(m, 1u64) == 0u64`.
  Without the shift lemma: "postcondition not satisfied" on `aligned(r as nat, k as nat),`, and
  the same "requires not satisfied". Without the mask lemma at (b, k): only that "requires not
  satisfied". Without step 3, or without the mask lemma at (b, k + 1): "postcondition not
  satisfied" on `aligned(b as nat, (k + 1) as nat) ==> r == b + pow2(k as nat),` and on
  `aligned(r as nat, (k + 1) as nat) <==> !aligned(b as nat, (k + 1) as nat),`; tree also ✘
  `r + pow2(old(k)) == old(b)`. Without the mask lemma at (r, k): "postcondition not satisfied"
  on `aligned(r as nat, k as nat),`. Without the mask lemma at (r, k + 1): "postcondition not
  satisfied" on the `<==>` clause alone. Without the bound on m: "postcondition not satisfied"
  on `r + pow2(k as nat) <= b || b + pow2(k as nat) <= r,` and on the
  `==> r == b + pow2(k as nat)` clause.
*/
// BEGIN SPEC
spec fn aligned(b: nat, k: nat) -> bool {
    b % pow2(k) == 0
}

fn buddy_of(b: u64, k: u64) -> (r: u64)
    requires
        k < 10,
        b < 0x1_0000_0000,
        aligned(b as nat, k as nat),
    ensures
        r < 0x1_0000_0000,
        aligned(r as nat, k as nat),
        r != b,
        r + pow2(k as nat) <= b || b + pow2(k as nat) <= r,
        aligned(b as nat, (k + 1) as nat) ==> r == b + pow2(k as nat),
        !aligned(b as nat, (k + 1) as nat) ==> r + pow2(k as nat) == b,
        aligned(r as nat, (k + 1) as nat) <==> !aligned(b as nat, (k + 1) as nat),
// END SPEC
{
    let m: u64 = 1u64 << k;
    let r: u64 = b ^ m;
    proof {
        lemma_u64_pow2_no_overflow(k as nat);
        lemma_u64_shl_is_mul(1u64, k);
        lemma_pow2_unfold((k + 1) as nat);
        lemma_u64_low_bits_mask_is_mod(b, k as nat);
        lemma_u64_low_bits_mask_is_mod(b, (k + 1) as nat);
        lemma_u64_low_bits_mask_is_mod(r, k as nat);
        lemma_u64_low_bits_mask_is_mod(r, (k + 1) as nat);
        // WHY: m <= 512 lets the verifier read add(b, m) as b + m outside bit_vector (no wrap).
        assert(m <= 512u64 && r < 0x1_0000_0000u64 && r & sub(m, 1u64) == 0u64
            && (r & sub(add(m, m), 1u64) == 0u64 <==> b & sub(add(m, m), 1u64) != 0u64)
            && (b & sub(add(m, m), 1u64) == 0u64 ==> r == add(b, m))
            && (b & sub(add(m, m), 1u64) != 0u64 ==> add(r, m) == b)) by (bit_vector)
            requires m == 1u64 << k, k < 10u64, b < 0x1_0000_0000u64, b & sub(m, 1u64) == 0u64, r == b ^ m;
    }
    r
}

/* SKELETON · parent_of
  1. Code: m = 1u64 << k and p = b & !m (clear the bit of order k). Then a proof { } block.
  2. Steps 2-4 of buddy_of: m == pow2(k), pow2(k + 1) == 2 * pow2(k), and the mask lemma at
     (b, k) and at (b, k + 1).                                                             R1 R2 R3
  3. One bit_vector assert from what m and p are, k < 10u64 and b's k low bits. It concludes:
     p's k+1 low bits are 0; p <= b; p == b when b's k+1 low bits are 0, add(p, m) == b
     otherwise; and the bound on m.                                                          R4 R5
  4. The mask lemma at (p, k + 1) gives aligned(p, k + 1).                                     R3
  The containment clause b + pow2(k) <= p + pow2(k + 1) then follows from step 3's cases and
  pow2(k + 1) == 2 * pow2(k), with no step of its own.
  Checkpoints (read as in buddy_of). Without the mask lemma at (b, k): "requires not satisfied"
  on `b & sub(m, 1u64) == 0u64`. Without step 2's unfolding of pow2: "postcondition not
  satisfied" on `aligned(p as nat, (k + 1) as nat),` and on
  `b + pow2(k as nat) <= p + pow2((k + 1) as nat),`; tree also ✘ `p == old(b)`. Without the
  mask lemma at (b, k + 1): "postcondition not satisfied" on
  `aligned(b as nat, (k + 1) as nat) ==> p == b,` alone. Without the mask lemma at (p, k + 1):
  "postcondition not satisfied" on `aligned(p as nat, (k + 1) as nat),` alone. Without the bound
  on m: "postcondition not satisfied" on `aligned(p as nat, (k + 1) as nat),` and on
  `aligned(b as nat, (k + 1) as nat) ==> p == b,`; tree also ✘ `p + pow2(old(k)) == old(b)`.
*/
// BEGIN SPEC
fn parent_of(b: u64, k: u64) -> (p: u64)
    requires
        k < 10,
        b < 0x1_0000_0000,
        aligned(b as nat, k as nat),
    ensures
        aligned(p as nat, (k + 1) as nat),
        p <= b,
        b + pow2(k as nat) <= p + pow2((k + 1) as nat),
        aligned(b as nat, (k + 1) as nat) ==> p == b,
        !aligned(b as nat, (k + 1) as nat) ==> p + pow2(k as nat) == b,
// END SPEC
{
    let m: u64 = 1u64 << k;
    let p: u64 = b & !m;
    proof {
        lemma_u64_pow2_no_overflow(k as nat);
        lemma_u64_shl_is_mul(1u64, k);
        lemma_pow2_unfold((k + 1) as nat);
        lemma_u64_low_bits_mask_is_mod(b, k as nat);
        lemma_u64_low_bits_mask_is_mod(b, (k + 1) as nat);
        lemma_u64_low_bits_mask_is_mod(p, (k + 1) as nat);
        // WHY: the bit_vector solver sees only its requires, so b's low bits are restated there.
        assert(m <= 512u64 && p <= b && p & sub(add(m, m), 1u64) == 0u64
            && (b & sub(add(m, m), 1u64) == 0u64 ==> p == b)
            && (b & sub(add(m, m), 1u64) != 0u64 ==> add(p, m) == b)) by (bit_vector)
            requires m == 1u64 << k, k < 10u64, b & sub(m, 1u64) == 0u64, p == b & !m;
    }
    p
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every clause is arithmetic and every operation is bits: bridge them with the vstd lemmas
    (R1 for the shift, R3 for the masks), prove the bit facts in one bit_vector assert (R4),
    and come back with R3 again. W1 is the same round trip on a simpler operation.
H2. "b is the lower half" is aligned(b, k + 1), that is b's k+1 low bits are 0: the mask lemma
    at k + 1 plus pow2(k + 1) == 2 * pow2(k) (R2) makes the mask sub(add(m, m), 1u64). Split
    the bit facts on it inside the bit_vector conclusion with ==>. Put m <= 512u64 in that
    conclusion too, or add(b, m) never becomes b + m outside (R5).
H3. buddy_of, after the lemma calls at (b, k), (b, k + 1), (r, k), (r, k + 1):
      assert(m <= 512u64 && r < 0x1_0000_0000u64 && r & sub(m, 1u64) == 0u64
          && (b & sub(add(m, m), 1u64) == 0u64 ==> r == add(b, m))
          && ...) by (bit_vector)
          requires m == 1u64 << k, k < 10u64, b < 0x1_0000_0000u64, b & sub(m, 1u64) == 0u64, r == b ^ m;
    The `...` is two more conjuncts for you to write: the case where b is the upper half, and
    how r's k+1 low bits relate to b's (for the `<==>` clause).
    parent_of: the same shape with p == b & !m in the requires, concluding what its SKELETON
      step 3 lists.
*/
