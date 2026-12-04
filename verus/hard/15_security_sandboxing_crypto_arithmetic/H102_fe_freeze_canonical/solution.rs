// H102 | Canonical field representative | 30-60 min | radix-2^51 limbs, carry chain that computes a quotient, two-sided bounds instead of /, branch-free conditional subtraction, exec helper ensures as a proof summary, & and >> split lemma by (bit_vector), milestones
// GOAL
//   curve25519-dalek's u64 backend stores an element of the field mod p = 2^255 - 19 as five
//   u64 limbs h[0..5] of radix 2^51: val(h) = h[0] + h[1]*2^51 + h[2]*2^102 + h[3]*2^153 +
//   h[4]*2^204 over unbounded integers (pow2_51() is 2^51, and so on). After a weak reduction
//   (M182's fe_sub) the limbs are just above 51 bits, h[0] < 2^51 + 19*2^13 and
//   h[1..5] < 2^51 + 2^13, so val(h) may be >= p and one number has several limb arrays. Write
//   the first half of dalek's FieldElement51::to_bytes, which picks the canonical one: return r
//   with every limb < 2^51 and val(r) == val(h) % p() (% is the non-negative remainder), the
//   unique representative in [0, p). The algorithm: the quotient q (1 if val(h) >= p, else 0)
//   is the carry out of the top limb of val(h) + 19, since val(h) >= p exactly when
//   val(h) + 19 >= 2^255. So q = (h[0] + 19) >> 51, then q = (h[i] + q) >> 51 for i = 1..4.
//   Then add 19q to limb 0 and carry limb by limb: t_0 = h[0] + 19q and
//   t_i = h[i] + (t_{i-1} >> 51) for i = 1..4, and r[i] = t_i & (2^51 - 1), the low 51 bits of
//   t_i. Masking the top word t_4 drops its carry t_4 >> 51 (worth 2^255), which is q, so the
//   value drops by q * 2^255 - 19q = q * p. q depends on secret data, so the code has no
//   branches: if, match, the loop keywords, && and || (which short-circuit) are banned, proof
//   code included, and so are % and / (and checked_rem, checked_div), as in M182. The check
//   enforces only these words, not constant time: a table indexed by q, or a library call that
//   branches inside (19u64.checked_mul(q).unwrap_or(0)), would leak and still pass. Avoid them.
// BANNED: if, match, while, loop, for, &&, ||, %, /, checked_rem, checked_div
//
// GUIDE
//   Entries R1–R5 and a worked combination W1, each an experiment (toggle its step, see the error it fixes).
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

/* SKELETON · fe_freeze
  The two milestones below fe_freeze are its helpers: prove them first (bottom-up).
  1. split_limb (milestone): M182's lemma on ONE plain u64 word x. Two ensures, each by its
     own assert … by (bit_vector).                                                            R1
  2. quotient (milestone): dalek's q chain. x_0 = h[0] + 19, x_i = h[i] + (x_{i-1} >> 51) for
     i = 1..4, return x_4 >> 51. Call split_limb on each x_i, in a proof block right after it is
     computed: the split bounds the carry that the next addition adds, and it makes
     val(h) + 19 = (the five kept 51-bit parts) + q * 2^255 linear arithmetic.                R2
     The ensures is a two-sided bound by p instead of a `/`. The verifier derives it alone from
     the split facts and the limb bounds in `requires` (they give val(h) < 2p).                R3
  3. fe_freeze: let q = quotient(h); first. That call's ensures is all fe_freeze learns about
     q, and the ten split facts behind it stay inside quotient.                               R4
  4. The conditional subtraction: t_0 = h[0] + 19 * q, t_i = h[i] + (t_{i-1} >> 51), a
     split_limb call on each t_i, and the result [t_0 & mask, …, t_4 & mask] with the mask
     0x7_FFFF_FFFF_FFFF = 2^51 - 1. The top mask drops the carry t_4 >> 51, which is q.       R5
  5. Nothing after that: val(r) == val(h) - q * p() with 0 <= val(r) < p() is linear, and the
     % ensures by the literal p() follows by itself.
  Checkpoints. The q chain written inside fe_freeze instead of in quotient (the same lines,
  no helper): "Resource limit (rlimit) exceeded" on fe_freeze. In quotient, without the split
  on x_0: "possible arithmetic underflow/overflow" on x_1's addition, and "postcondition not
  satisfied" on q * p() <= val(*h). Without the split on x_4: "postcondition not satisfied" on
  q <= 1 and on q * p() <= val(*h). Starting from h[0] instead of h[0] + 19: "postcondition
  not satisfied" on val(*h) < q * p() + p(). In fe_freeze, without the split on t_0: "possible
  arithmetic underflow/overflow" on t_1's addition and "postcondition not satisfied" on the
  limb bound. Without the split on t_4, or with t_4 not masked: "postcondition not satisfied"
  on both ensures. 19 * q replaced by q: "postcondition not satisfied" on the % ensures, and
  so with either bound by p deleted from quotient's ensures. q <= 1 follows from those two
  bounds and is a shortcut: without it fe_freeze still passes ./check (rlimit 10) but exceeds
  the strict limit 5. Likewise the q chain inlined with only the two bounds by p asserted after
  it passes ./check but not limit 5; with all three of quotient's ensures asserted it passes
  both, since the asserts then do the helper's job. The helper is the intended route.
*/
// BEGIN SPEC
fn fe_freeze(h: &[u64; 5]) -> (r: [u64; 5])
    requires
        h[0] < pow2_51() + 19 * 0x2000,  // 2^51 + 19 * 2^13
        forall|i: int| 1 <= i < 5 ==> h[i] < pow2_51() + 0x2000,  // 2^51 + 2^13
    ensures
        forall|i: int| 0 <= i < 5 ==> r[i] < pow2_51(),
        val(r) == val(*h) % p(),
// END SPEC
{
    // WHY: q comes from a helper. Its ensures is all this function learns about q; with the
    // q chain written here, its facts and this chain's together exceed the resource limit.
    let q = quotient(h);
    // conditional subtraction of q * p, branch-free: add 19q, carry, drop the 2^255 bit
    let t0 = h[0] + 19 * q;
    proof { split_limb(t0); }
    let t1 = h[1] + (t0 >> 51);
    proof { split_limb(t1); }
    let t2 = h[2] + (t1 >> 51);
    proof { split_limb(t2); }
    let t3 = h[3] + (t2 >> 51);
    proof { split_limb(t3); }
    let t4 = h[4] + (t3 >> 51);
    proof { split_limb(t4); }
    // WHY: masking t4 drops its carry t4 >> 51, worth 2^255; it equals q because val(h) - q * p
    // and the masked value both lie in [0, 2^255).
    [
        t0 & 0x7_FFFF_FFFF_FFFF,
        t1 & 0x7_FFFF_FFFF_FFFF,
        t2 & 0x7_FFFF_FFFF_FFFF,
        t3 & 0x7_FFFF_FFFF_FFFF,
        t4 & 0x7_FFFF_FFFF_FFFF,
    ]
}

// MILESTONE (optional: change or delete)
// Splitting one word at bit 51: the kept part x & (2^51 - 1) and the carry x >> 51.
proof fn split_limb(x: u64)
    ensures
        x & 0x7_FFFF_FFFF_FFFF < pow2_51(),
        x == (x & 0x7_FFFF_FFFF_FFFF) + (x >> 51) * pow2_51(),
{
    assert(x & 0x7_FFFF_FFFF_FFFF < pow2_51()) by (bit_vector);
    assert(x == (x & 0x7_FFFF_FFFF_FFFF) + (x >> 51) * pow2_51()) by (bit_vector);
}

// MILESTONE (optional: change or delete)
// q is 1 when val(h) >= p and 0 otherwise, stated as a two-sided bound by p.
fn quotient(h: &[u64; 5]) -> (q: u64)
    requires
        h[0] < pow2_51() + 19 * 0x2000,
        forall|i: int| 1 <= i < 5 ==> h[i] < pow2_51() + 0x2000,
    ensures
        q <= 1,
        q * p() <= val(*h),
        val(*h) < q * p() + p(),
{
    // val(h) >= p exactly when val(h) + 19 >= 2^255: carry h + 19 and keep the top carry
    let x0 = h[0] + 19;
    proof { split_limb(x0); }
    let x1 = h[1] + (x0 >> 51);
    proof { split_limb(x1); }
    let x2 = h[2] + (x1 >> 51);
    proof { split_limb(x2); }
    let x3 = h[3] + (x2 >> 51);
    proof { split_limb(x3); }
    let x4 = h[4] + (x3 >> 51);
    proof { split_limb(x4); }
    x4 >> 51
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. W1 is the plan on a 2-limb toy field: a quotient helper whose ensures is a two-sided bound
    (R2's carry chain on the value plus the offset, R3), called first (R4), then R5's
    add-and-mask. Use five u64 limbs, bit 51, and 19 for both the offset and the factor.
H2. quotient: five words x_0..x_4, each split right after it is computed, return x_4 >> 51.
    fe_freeze: q = quotient(h), then the same chain starting from h[0] + 19 * q, each word
    split, and the five words masked. Keep the q chain out of fe_freeze: inlined, its facts
    and the second chain's together exceed the resource limit.
H3. split_limb: assert(x & 0x7_FFFF_FFFF_FFFF < pow2_51()) by (bit_vector); and the same for
            the equation.
    quotient: let x0 = h[0] + 19;  proof { split_limb(x0); }
              let x1 = h[1] + (x0 >> 51);  proof { split_limb(x1); }  … x4 …  x4 >> 51
    fe_freeze: let q = quotient(h);
               let t0 = h[0] + 19 * q;  proof { split_limb(t0); }
               let t1 = h[1] + (t0 >> 51);  proof { split_limb(t1); }  … t4 …
               [t0 & 0x7_FFFF_FFFF_FFFF, t1 & 0x7_FFFF_FFFF_FFFF, …, t4 & 0x7_FFFF_FFFF_FFFF]
*/
