// M182 | Field subtraction with bias and weak reduction | 10-15 min | radix-2^51 limbs, bias by 16p against u64 underflow, & and >> split lemma by (bit_vector), carry chain with 2^255 = 19 (mod p), linear val with inline literal weights
// GOAL
//   curve25519-dalek's u64 backend stores an element of the field mod p = 2^255 - 19 as five
//   u64 limbs l[0..5] of radix 2^51: val(l) = l[0] + l[1]*2^51 + l[2]*2^102 + l[3]*2^153 +
//   l[4]*2^204 over unbounded integers (pow2_51() is 2^51, and so on). Limbs may grow past 51
//   bits between operations. Write dalek's FieldElement51::sub: for a, b with every limb < 2^54,
//   return r with val(r) % p() == (val(a) - val(b)) % p() (% is the non-negative remainder) and
//   limbs just above 51 bits: r[0] < 2^51 + 19*2^13, r[1..5] < 2^51 + 2^13. a[i] - b[i] can go
//   below 0, so first add 16p limb by limb: 16(2^51 - 19) to limb 0 and 16(2^51 - 1) to limbs
//   1-4, which adds 16p to the value. Then weak-reduce: of each sum t_i keep the low 51 bits,
//   t_i & (2^51 - 1), and carry c_i = t_i >> 51 into limb i + 1. The top carry c_4 is worth
//   c_4 * 2^255 = c_4 * p + 19 * c_4, so it goes into limb 0 as 19 * c_4. % and / (and
//   checked_rem, checked_div) are banned: with them the carry chain verifies with no proof.
// BANNED: %, /, checked_rem, checked_div
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
#[verifier::inline]
spec fn pow2_51() -> int { 0x8_0000_0000_0000int }

#[verifier::inline]
spec fn pow2_102() -> int { 0x40_0000_0000_0000_0000_0000_0000int }

#[verifier::inline]
spec fn pow2_153() -> int { 0x200_0000_0000_0000_0000_0000_0000_0000_0000_0000int }

#[verifier::inline]
spec fn pow2_204() -> int { 0x1000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int }

// p = 2^255 - 19
#[verifier::inline]
spec fn p() -> int { 0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFEDint }

spec fn val(l: [u64; 5]) -> int {
    l[0] + l[1] * pow2_51() + l[2] * pow2_102() + l[3] * pow2_153() + l[4] * pow2_204()
}
// END SPEC

proof fn split_limb(x: u64)
    ensures
        x & 0x7_FFFF_FFFF_FFFF < pow2_51(),
        x == (x & 0x7_FFFF_FFFF_FFFF) + (x >> 51) * pow2_51(),
{
    assert(x & 0x7_FFFF_FFFF_FFFF < pow2_51()) by (bit_vector);
    assert(x == (x & 0x7_FFFF_FFFF_FFFF) + (x >> 51) * pow2_51()) by (bit_vector);
}

/* SKELETON · fe_sub
  1. Above the function, a helper proof fn on ONE plain u64 word x: what splitting it at bit 51
     gives. Two ensures: the kept limb x & 0x7_FFFF_FFFF_FFFF (the mask 2^51 - 1) is < 2^51, and
     x == (x & 0x7_FFFF_FFFF_FFFF) + (x >> 51) * 2^51. Each proved by its own
     assert … by (bit_vector). (The carry's bound, x >> 51 < 2^13, then follows by itself.)       R2
  2. The five biased differences t_i = a[i] + bias_i - b[i], the bias added BEFORE b[i] is
     subtracted: bias_0 = 0x7F_FFFF_FFFF_FED0 = 16(2^51 - 19), bias_1..4 = 0x7F_FFFF_FFFF_FFF0
     = 16(2^51 - 1). From the limb bounds the verifier proves by itself that nothing over- or
     underflows.                                                                                R1
  3. Call the helper on each t_i in a proof block.                                              R3
  4. The carries c_i = t_i >> 51 and the result, as an array literal:
       r[0] = (t_0 & mask) + 19 * c_4,   r[i] = (t_i & mask) + c_{i-1} for i = 1..4.          R3, R4
  5. Nothing after that. With every split known, val(r) == val(a) - val(b) + (16 - c_4) * p is
     linear arithmetic (the weights and p() are literals), and the % ensures follows by itself.  R4
  Checkpoints. Without the helper call on t_0: "possible arithmetic underflow/overflow" on
  (t_0 & mask) + 19 * c_4 and on (t_1 & mask) + c_0 (the default solver knows nothing about &
  and >>). Without the call on t_4, or without the helper's equation (the carry's bound comes
  from it): the same error on (t_0 & mask) + 19 * c_4 and on 19 * c_4 itself. The helper
  without its `< 2^51` ensures: "postcondition not satisfied" on both bound ensures. A helper
  assert without by (bit_vector): "assertion failed". A limb computed as a[i] - b[i] + bias_i
  (bias too late): "possible arithmetic underflow/overflow" there. Limb 0 biased by
  0x7F_FFFF_FFFF_FFF0 (val off by 16 * 18), or r[0] without + 19 * c_4: "postcondition not
  satisfied" on the % ensures.
*/
// BEGIN SPEC
fn fe_sub(a: &[u64; 5], b: &[u64; 5]) -> (r: [u64; 5])
    requires
        forall|i: int| 0 <= i < 5 ==> a[i] < 0x40_0000_0000_0000,  // 2^54
        forall|i: int| 0 <= i < 5 ==> b[i] < 0x40_0000_0000_0000,
    ensures
        r[0] < pow2_51() + 19 * 0x2000,  // 2^51 + 19 * 2^13
        forall|i: int| 1 <= i < 5 ==> r[i] < pow2_51() + 0x2000,  // 2^51 + 2^13
        val(r) % p() == (val(*a) - val(*b)) % p(),
// END SPEC
{
    // bias: add 16p limb by limb before subtracting, so no limb goes below 0
    let t = [
        a[0] + 0x7F_FFFF_FFFF_FED0 - b[0],
        a[1] + 0x7F_FFFF_FFFF_FFF0 - b[1],
        a[2] + 0x7F_FFFF_FFFF_FFF0 - b[2],
        a[3] + 0x7F_FFFF_FFFF_FFF0 - b[3],
        a[4] + 0x7F_FFFF_FFFF_FFF0 - b[4],
    ];
    // WHY: the default solver knows nothing about & and >>; without these calls even the
    // additions below may overflow as far as it knows.
    proof {
        split_limb(t[0]);
        split_limb(t[1]);
        split_limb(t[2]);
        split_limb(t[3]);
        split_limb(t[4]);
    }
    let c0 = t[0] >> 51;
    let c1 = t[1] >> 51;
    let c2 = t[2] >> 51;
    let c3 = t[3] >> 51;
    let c4 = t[4] >> 51;
    // weak reduction: c4 * 2^255 = c4 * p + 19 * c4, so the top carry re-enters limb 0 times 19
    [
        (t[0] & 0x7_FFFF_FFFF_FFFF) + 19 * c4,
        (t[1] & 0x7_FFFF_FFFF_FFFF) + c0,
        (t[2] & 0x7_FFFF_FFFF_FFFF) + c1,
        (t[3] & 0x7_FFFF_FFFF_FFFF) + c2,
        (t[4] & 0x7_FFFF_FFFF_FFFF) + c3,
    ]
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. W1 is the plan on a 2-limb toy field: split helper (R2), calls (R3), the top carry folded in
    with its factor (R4). Add R1's bias first, since this is a subtraction, and use 5 limbs,
    bit 51 and the factor 19 (2^255 = p + 19).
H2. Helper: proof fn split_limb(x: u64) with two ensures, the kept limb < pow2_51() and
    x == kept + carry * pow2_51(), each by (bit_vector). In fe_sub: the array t of biased
    differences, one helper call per t[i], the carries, then the result array.
H3. ensures x & 0x7_FFFF_FFFF_FFFF < pow2_51(),
            x == (x & 0x7_FFFF_FFFF_FFFF) + (x >> 51) * pow2_51(),
    body:   let t = [a[0] + 0x7F_FFFF_FFFF_FED0 - b[0], a[1] + 0x7F_FFFF_FFFF_FFF0 - b[1], …];
            proof { split_limb(t[0]); … split_limb(t[4]); }
            let c0 = t[0] >> 51; … let c4 = t[4] >> 51;
            [(t[0] & 0x7_FFFF_FFFF_FFFF) + 19 * c4, (t[1] & 0x7_FFFF_FFFF_FFFF) + c0, …]
*/
