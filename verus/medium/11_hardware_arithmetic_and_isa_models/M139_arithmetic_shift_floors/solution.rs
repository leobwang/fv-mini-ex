// M139 | Arithmetic shift right is floor division | 15-20 min | signed() convention, bitwise NOT in bit_vector, vstd shift and div_mod lemmas, floor division of a negative int, vstd distributive lemma
// GOAL
//   x is a 32-bit register and k < 32 a shift amount: RV32I SRA/SRAI (RISC-V Unprivileged ISA
//   20191213; the arithmetic right shift only, shamt = k). signed(x) is the two's-complement value
//   of a u32 x: x if x < 2^31, else x - 2^32. sra(x, k) reads x as an i32, shifts it right k places
//   arithmetically (copying the sign bit, bit 31, into the k bits shifted in) and reads the result
//   back as a u32. pow2(n) is 2^n (vstd's, on nat). Prove that the shift is division by 2^k
//   rounded toward minus infinity. Spec `/` on int is Euclidean division (7 / -2 == -3); for a
//   positive divisor, the only kind here, that is floor division (-7 / 2 == -4).
//   Banned: nonlinear_arith and the `nonlinear` attribute. Given the right facts, one such call
//   proves the floor division of the negative case, which is the step this exercise teaches.
// BANNED: nonlinear_arith, nonlinear
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma_pow2_pos};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};
use vstd::arithmetic::mul::lemma_mul_is_distributive_sub;
use vstd::bits::lemma_u32_shr_is_div;

verus! {

/* SKELETON · sra_floor
  1. Every division below is by p = pow2(k as nat), so first make p > 0 known.                R1
  2. Split on the sign bit: if x < 0x8000_0000 { … } else { … }.
  3. Case x < 2^31. The cast fits, so the ordinary solver already knows that sra(x, k) is the
     logical shift x >> k (E112). Only `>>` as a division is missing.                         R2
  4. Case x >= 2^31, bits. Shifting x in ones is the same as shifting its complement !x in
     zeros and complementing the result: sra(x, k) and (!x) >> k are bitwise complements.
     Write that as one bit-vector fact guarded by the case, as a sum the ordinary solver can
     use (E112), and also the value of !x as a sum.                                           R3
  5. Case x >= 2^31, numbers. Name y = (!x) as int. The shift lemma at !x (R2) and the step-4
     facts reduce the goal to floor division of a negative number:
     (-1 - y) / p == -1 - y / p. Prove it as W1 does: the division identity for y (R4), then the
     converse lemma at -1 - y with the quotient and remainder you expect (R5). Its requires
     needs a product of two unknowns split over a difference: a vstd lemma (R6).        R4 R5 R6
  Checkpoints. Without step 1: "precondition not satisfied" on both div_mod lemma calls.
  Without the R2 call (either case): "postcondition not satisfied". With the step-4 fact not
  guarded: "bitvector assertion not satisfied". With it written `sra(x, k) == !((!x) >> k)`,
  or without the value of !x: "postcondition not satisfied". Without the R4 call or the R6
  call: "precondition not satisfied" on the converse call. Try a checkpoint on a copy of this
  file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
spec fn signed(x: u32) -> int {
    if x < 0x8000_0000 { x as int } else { x as int - 0x1_0000_0000 }
}

spec fn sra(x: u32, k: u32) -> u32 {
    ((x as i32) >> k) as u32
}

proof fn sra_floor(x: u32, k: u32)
    requires
        k < 32,
    ensures
        signed(sra(x, k)) == signed(x) / (pow2(k as nat) as int),
// END SPEC
{
    lemma_pow2_pos(k as nat);
    if x < 0x8000_0000 {
        lemma_u32_shr_is_div(x, k);
    } else {
        // WHY: `+` is int arithmetic even inside bit_vector, so the ordinary solver can use these
        // sums; `!((!x) >> k)` is just as true but opaque to it.
        assert(x >= 0x8000_0000u32 ==> sra(x, k) + ((!x) >> k) == 0xFFFF_FFFFu32) by (bit_vector);
        assert(x + !x == 0xFFFF_FFFFu32) by (bit_vector);
        lemma_u32_shr_is_div(!x, k);
        let p = pow2(k as nat) as int;
        let y = (!x) as int;
        let q = y / p;
        lemma_fundamental_div_mod(y, p);
        // WHY: gives p * (-1 - q) == p * -1 - p * q. With the identity's y == p * q + y % p, the
        // converse's equation -1 - y == (-1 - q) * p + (p - 1 - y % p) is then linear
        // arithmetic over the products. The ordinary solver does not distribute on its own.
        lemma_mul_is_distributive_sub(p, -1, q);
        lemma_fundamental_div_mod_converse(-1 - y, p, -1 - q, p - 1 - y % p);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two cases on the sign bit. The non-negative one is a vstd shift lemma (R2, W2). The
    negative one is a bit trick with !x (R3) followed by a floor-division fact (W1).
H2. lemma_pow2_pos first (R1). Case x < 2^31: lemma_u32_shr_is_div(x, k). Case x >= 2^31: a
    guarded bit-vector sum relating sra(x, k) and (!x) >> k, the sum x + !x, the shift lemma at
    !x, then (-1 - y) / p == -1 - y / p for y = (!x) as int as in W1 (R4, R6, R5). The quotient
    is -1 - y / p; the remainder is what is left of -1 - y, between 0 and p - 1.
H3. Case x >= 2^31, with p = pow2(k as nat) as int, y = (!x) as int, q = y / p:
        assert(x >= 0x8000_0000u32 ==> sra(x, k) + ((!x) >> k) == 0xFFFF_FFFFu32) by (bit_vector);
        assert(x + !x == 0xFFFF_FFFFu32) by (bit_vector);
        lemma_u32_shr_is_div(!x, k);
        lemma_fundamental_div_mod(y, p);
        lemma_mul_is_distributive_sub(p, -1, q);
    then the converse lemma at x = -1 - y, quotient -1 - q, remainder p - 1 - y % p.
*/
