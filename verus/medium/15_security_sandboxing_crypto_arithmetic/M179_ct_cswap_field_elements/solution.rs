// M179 | Constant-time conditional swap | 10-15 min | secret type behind mod privacy, closed view, wrapping_sub mask, masked XOR-swap, by (bit_vector), &mut [T; 5]
// GOAL
//   A field element mod 2^255 - 19 is five u64 limbs (curve25519-dalek's u64 backend). Here each
//   limb, and the bit swap, is a ct::SecretU64: its u64 sits in a field private to mod ct, and x@
//   (its closed view, that u64) exists only in specs and proofs. Outside mod ct no exec code can
//   read a secret (rustc E0616) or use x@ (spec mode), so no branch, loop bound or array index can
//   depend on swap or on a limb. The four ct fns are the trusted constant-time instructions
//   (branch-free bodies, each specified by its ensures on x@). So any body that verifies runs the
//   same calls on the same indices for every secret: constant time holds by construction, and
//   the ensures says what it computes. limbs(a) is the sequence of a's five views; old(a) /
//   final(a) are a at entry / at return. Swap a and b when swap@ == 1, leave both when
//   swap@ == 0 (RFC 7748 §5 cswap, dalek's conditional_swap), with masks: mask = 0 - swap
//   (wrapping) is all zeros or all ones; per limb t = mask & (a[i] ^ b[i]), a[i] ^= t, b[i] ^= t.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
mod ct {
    use vstd::prelude::*;

    pub struct SecretU64 {
        v: u64,
    }

    impl View for SecretU64 {
        type V = u64;

        closed spec fn view(&self) -> u64 {
            self.v
        }
    }

    pub fn zero() -> (r: SecretU64)
        ensures
            r@ == 0,
    {
        SecretU64 { v: 0 }
    }

    pub fn wrapping_sub(x: &SecretU64, y: &SecretU64) -> (r: SecretU64)
        ensures
            r@ == x@.wrapping_sub(y@),
    {
        SecretU64 { v: x.v.wrapping_sub(y.v) }
    }

    pub fn and(x: &SecretU64, y: &SecretU64) -> (r: SecretU64)
        ensures
            r@ == x@ & y@,
    {
        SecretU64 { v: x.v & y.v }
    }

    pub fn xor(x: &SecretU64, y: &SecretU64) -> (r: SecretU64)
        ensures
            r@ == x@ ^ y@,
    {
        SecretU64 { v: x.v ^ y.v }
    }
}

spec fn limbs(a: [ct::SecretU64; 5]) -> Seq<u64> {
    a@.map_values(|x: ct::SecretU64| x@)
}
// END SPEC

proof fn xor_swap_limb(m: u64, x: u64, y: u64)
    ensures
        m == 0xFFFF_FFFF_FFFF_FFFF ==> x ^ (m & (x ^ y)) == y,
        m == 0xFFFF_FFFF_FFFF_FFFF ==> y ^ (m & (x ^ y)) == x,
        m == 0 ==> x ^ (m & (x ^ y)) == x,
        m == 0 ==> y ^ (m & (x ^ y)) == y,
{
    assert(m == 0xFFFF_FFFF_FFFF_FFFF ==> x ^ (m & (x ^ y)) == y) by (bit_vector);
    assert(m == 0xFFFF_FFFF_FFFF_FFFF ==> y ^ (m & (x ^ y)) == x) by (bit_vector);
    assert(m == 0 ==> x ^ (m & (x ^ y)) == x) by (bit_vector);
    assert(m == 0 ==> y ^ (m & (x ^ y)) == y) by (bit_vector);
}

/* SKELETON · ct_cswap
  1. The mask from the bit: mask = ct::wrapping_sub(&ct::zero(), swap). From its ensures and
     swap@ <= 1 the verifier knows swap@ == 0 ==> mask@ == 0 and
     swap@ == 1 ==> mask@ == 0xFFFF_FFFF_FFFF_FFFF.                                           R1
  2. Above the function, a helper proof fn on plain u64 words for ONE limb: for the mask m and
     limbs x, y, what x ^ (m & (x ^ y)) and y ^ (m & (x ^ y)) are, one ensures per mask value
     and per output, each written as  m == <value> ==> … == … . Four ensures, each proved by an
     assert … by (bit_vector) of the same implication.                                       R2, R3
  3. Per limb, i = 0 to 4 in straight-line code: call the helper on mask@, a[i]@, b[i]@ in a
     proof block BEFORE the writes (so it speaks about the old limbs), then
     t = and(mask, xor(a[i], b[i])), a[i] = xor(a[i], t), b[i] = xor(b[i], t).                R4
  4. Nothing after the writes: each ensures compares two 5-entry sequences limbs(…) entry by
     entry, and every entry is known from step 3.                                            R5
  Checkpoints. Without the helper call for one limb: "postcondition not satisfied" on all four
  ensures (the default solver knows nothing about ^ and &). The helper's asserts without
  by (bit_vector): "assertion failed". An assert without its `m == … ==>` case: "bitvector
  assertion not satisfied" (bit_vector sees neither the requires nor earlier facts).
  ct::wrapping_sub(swap, &ct::zero()) (operands swapped, so mask@ == swap@): "postcondition not
  satisfied" on the two swap@ == 1 ensures.
*/
// BEGIN SPEC
fn ct_cswap(swap: &ct::SecretU64, a: &mut [ct::SecretU64; 5], b: &mut [ct::SecretU64; 5])
    requires
        swap@ <= 1,
    ensures
        swap@ == 1 ==> limbs(*final(a)) == limbs(*old(b)),
        swap@ == 1 ==> limbs(*final(b)) == limbs(*old(a)),
        swap@ == 0 ==> limbs(*final(a)) == limbs(*old(a)),
        swap@ == 0 ==> limbs(*final(b)) == limbs(*old(b)),
// END SPEC
{
    let mask = ct::wrapping_sub(&ct::zero(), swap);
    proof { xor_swap_limb(mask@, a[0]@, b[0]@); }
    let t = ct::and(&mask, &ct::xor(&a[0], &b[0]));
    a[0] = ct::xor(&a[0], &t);
    b[0] = ct::xor(&b[0], &t);

    proof { xor_swap_limb(mask@, a[1]@, b[1]@); }
    let t = ct::and(&mask, &ct::xor(&a[1], &b[1]));
    a[1] = ct::xor(&a[1], &t);
    b[1] = ct::xor(&b[1], &t);

    proof { xor_swap_limb(mask@, a[2]@, b[2]@); }
    let t = ct::and(&mask, &ct::xor(&a[2], &b[2]));
    a[2] = ct::xor(&a[2], &t);
    b[2] = ct::xor(&b[2], &t);

    proof { xor_swap_limb(mask@, a[3]@, b[3]@); }
    let t = ct::and(&mask, &ct::xor(&a[3], &b[3]));
    a[3] = ct::xor(&a[3], &t);
    b[3] = ct::xor(&b[3], &t);

    proof { xor_swap_limb(mask@, a[4]@, b[4]@); }
    let t = ct::and(&mask, &ct::xor(&a[4], &b[4]));
    a[4] = ct::xor(&a[4], &t);
    b[4] = ct::xor(&b[4], &t);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The mask is R1's sub(zero, bit); the swap itself is W1's per-limb plan with XOR instead of a
    select. The verifier knows nothing about ^ and & by itself: the facts come from a helper proof
    fn on u64 words proved by bit_vector (R2, R3), called on each limb's view before the limb is
    overwritten (R4).
H2. Helper: proof fn xor_swap_limb(m: u64, x: u64, y: u64) with four ensures, one per (mask value,
    output). For m all ones, x ^ (m & (x ^ y)) is y and y ^ (m & (x ^ y)) is x; for m == 0 both
    stay. Prove each by (bit_vector), written as an implication (R3).
H3. ensures m == 0xFFFF_FFFF_FFFF_FFFF ==> x ^ (m & (x ^ y)) == y,
            m == 0xFFFF_FFFF_FFFF_FFFF ==> y ^ (m & (x ^ y)) == x,
            m == 0 ==> x ^ (m & (x ^ y)) == x,   m == 0 ==> y ^ (m & (x ^ y)) == y,
    body, per limb:  proof { xor_swap_limb(mask@, a[0]@, b[0]@); }
                     let t = ct::and(&mask, &ct::xor(&a[0], &b[0]));
                     a[0] = ct::xor(&a[0], &t);   b[0] = ct::xor(&b[0], &t);
*/
