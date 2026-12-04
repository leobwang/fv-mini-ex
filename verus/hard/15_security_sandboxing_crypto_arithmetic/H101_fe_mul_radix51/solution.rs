// H101 | Field multiplication in radix 2^51 | 1-2 h | radix-2^51 limbs, u128 wide products, nonlinear_arith bounds with requires, row-by-row product expansion with nonlinear_arith, fold 2^255 = 19 (mod p), u128 carry chain with a & and >> split lemma, narrowing casts, lemma_mod_multiples_vanish, helper fns to stay under the rlimit, milestones
// GOAL
//   curve25519-dalek's u64 backend stores an element of the field mod p = 2^255 - 19 as five
//   u64 limbs l[0..5] of radix 2^51: val(l) = l[0] + l[1]*2^51 + l[2]*2^102 + l[3]*2^153 +
//   l[4]*2^204 over unbounded integers (pow2_51() is 2^51, and so on). Write dalek's
//   FieldElement51::mul: for a, b with every limb < 2^54, return r with every limb < 2^52 and
//   val(r) % p() == (val(a) * val(b)) % p() (% is the non-negative remainder). The schoolbook
//   product has nine columns, of weights 2^0 .. 2^408. Since 2^255 = p + 19, the columns of
//   weight 2^(255 + 51j) fold into column j times 19, leaving five u128 accumulators
//     c0 = a0 b0 + 19 (a1 b4 + a2 b3 + a3 b2 + a4 b1)    c1 = a0 b1 + a1 b0 + 19 (a2 b4 + a3 b3 + a4 b2)
//     c2 = a0 b2 + a1 b1 + a2 b0 + 19 (a3 b4 + a4 b3)    c3 = a0 b3 + a1 b2 + a2 b1 + a3 b0 + 19 a4 b4
//     c4 = a0 b4 + a1 b3 + a2 b2 + a3 b1 + a4 b0         (ai = a[i], bj = b[j]; each product in u128)
//   Then a carry chain: of each accumulator keep the low 51 bits, c & (2^51 - 1), and add the
//   carry c >> 51 to the next one; the top carry goes into limb 0 times 19, and one more carry
//   moves from limb 0 to limb 1. / and checked_div are banned (an exec x / 2^51 is the carry
//   with no proof), and so is the `nonlinear` attribute: each product fact is one
//   `by (nonlinear_arith)` step. % stays allowed: alone it does not give the carry.
// BANNED: /, checked_div, nonlinear
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_mod_multiples_vanish;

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

/* SKELETON · fe_mul
  Do the work in the four MILESTONE helpers below the function, in this order; fe_mul itself
  then only computes the five accumulators and calls them. One function holding everything
  sits at the edge of the resource limit (rlimit): measured, it passes at 10 only with every
  proof step below in place, and fails at 5. Keep each piece in its own helper.
  1. lemma_row: x times a radix-2^51 sum is the sum of the products x * b_j at the same
     weights. One assert … by (nonlinear_arith): the ensures itself, with radix51 or with the
     sums written out (both measured).                                                        R1
  2. lemma_mul_fold: name the second sum v; one nonlinear_arith step distributes v over the
     first sum (a0 * v + (a1 * v) * 2^51 + …); then lemma_row on each limb a_i. After those
     six lines the fold by 2^255 = p + 19 is linear: the weights and p() are literals.          R2
  3. mul_wide: one product in u128. Bound it first with a nonlinear_arith assert whose
     `requires` restates both input bounds; then (x as u128) * (y as u128) cannot overflow.     R3
  4. A helper of your own, split_limb(x: u128): M182's split at bit 51, on a u128 word. With
     mask = 0x7_FFFF_FFFF_FFFF (2^51 - 1), two ensures (the kept part x & mask is < 2^51; x is
     kept part + (x >> 51) * 2^51), each by (bit_vector).                                       R4
  5. weak_reduce: the carry chain. d1 = c1 + (c0 >> 51), d2 = c2 + (d1 >> 51), … up to d4;
     carry = d4 >> 51; e0 = (c0 & mask) + 19 * carry; the limbs are e0 & mask,
     (d1 & mask) + (e0 >> 51), d2 & mask, d3 & mask, d4 & mask, each cast to u64. Call
     split_limb on every word (c0, d1 … d4, e0) before its & or >> is used. Then a proof
     block: assert p() * carry + val(r) == radix51(c0, …, c4) (linear, no hint), and
     lemma_mod_multiples_vanish(carry as int, val(r), p()) on it.                          R4, R5
  6. fe_mul: c0 … c4 as in the GOAL, each product a mul_wide call; r = weak_reduce(…). Then a
     proof block: lemma_mul_fold on the ten limbs as int, and lemma_mod_multiples_vanish(k,
     C, p()), where C is radix51(c0, …, c4) and k is the multiple of p in lemma_mul_fold's
     ensures.                                                                                  R5
  Checkpoints. In fe_mul, without the lemma_mod_multiples_vanish call: "Resource limit
  (rlimit) exceeded" on fe_mul. Without the lemma_mul_fold call: the same, or "postcondition not
  satisfied" on val(r) % p() == … (measured: the first with the ten ints bound by two tuple lets,
  the second with ten separate lets). In
  weak_reduce, without the split_limb call on c0: "possible arithmetic underflow/overflow" on
  the d1 line and on the e0 line, and "assertion failed" on the linear assert below (./check
  lists the errors above its 25-line tail first); without the call on d4: "possible
  arithmetic underflow/overflow" twice on the e0 line. A wrong carry (the 19 left off, or no
  e0 >> 51 into limb 1): "assertion failed" on the linear assert. That last proof block is a
  margin, not a must: with it weak_reduce verifies at rlimit 2; without the assert, or without
  the call, it still passes ./check (rlimit 10), but measured it then fails at 5 once fe_mul
  is written differently ("rlimit exceeded" on weak_reduce), and without both it fails at 5
  as is. Keep both. mul_wide without its bound assert: "postcondition not satisfied" on
  r < 2^108 and "possible arithmetic underflow/overflow" on the product; the assert without
  the bound on y in its `requires`: "assertion failed". lemma_mul_fold without one lemma_row
  call, or without the distributing step: "postcondition not satisfied". lemma_row without
  its assert: "postcondition not satisfied".
*/
// BEGIN SPEC
fn fe_mul(a: &[u64; 5], b: &[u64; 5]) -> (r: [u64; 5])
    requires
        forall|i: int| 0 <= i < 5 ==> a[i] < 0x40_0000_0000_0000,  // 2^54
        forall|i: int| 0 <= i < 5 ==> b[i] < 0x40_0000_0000_0000,
    ensures
        forall|i: int| 0 <= i < 5 ==> r[i] < 0x10_0000_0000_0000,  // 2^52
        val(r) % p() == (val(*a) * val(*b)) % p(),
// END SPEC
{
    let c0 = mul_wide(a[0], b[0])
        + 19 * (mul_wide(a[1], b[4]) + mul_wide(a[2], b[3]) + mul_wide(a[3], b[2]) + mul_wide(a[4], b[1]));
    let c1 = mul_wide(a[0], b[1]) + mul_wide(a[1], b[0])
        + 19 * (mul_wide(a[2], b[4]) + mul_wide(a[3], b[3]) + mul_wide(a[4], b[2]));
    let c2 = mul_wide(a[0], b[2]) + mul_wide(a[1], b[1]) + mul_wide(a[2], b[0])
        + 19 * (mul_wide(a[3], b[4]) + mul_wide(a[4], b[3]));
    let c3 = mul_wide(a[0], b[3]) + mul_wide(a[1], b[2]) + mul_wide(a[2], b[1]) + mul_wide(a[3], b[0])
        + 19 * mul_wide(a[4], b[4]);
    let c4 = mul_wide(a[0], b[4]) + mul_wide(a[1], b[3]) + mul_wide(a[2], b[2]) + mul_wide(a[3], b[1])
        + mul_wide(a[4], b[0]);
    let r = weak_reduce(c0, c1, c2, c3, c4);
    // WHY: without these two calls the solver searches for the product's class mod p itself and
    // runs out of resources.
    proof {
        let (a0, a1, a2, a3, a4) = (a[0] as int, a[1] as int, a[2] as int, a[3] as int, a[4] as int);
        let (b0, b1, b2, b3, b4) = (b[0] as int, b[1] as int, b[2] as int, b[3] as int, b[4] as int);
        lemma_mul_fold(a0, a1, a2, a3, a4, b0, b1, b2, b3, b4);
        let k = radix51(a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1, a2 * b4 + a3 * b3 + a4 * b2,
            a3 * b4 + a4 * b3, a4 * b4, 0);
        lemma_mod_multiples_vanish(k, radix51(c0 as int, c1 as int, c2 as int, c3 as int, c4 as int), p());
    }
    r
}

// x0 + x1 * 2^51 + x2 * 2^102 + x3 * 2^153 + x4 * 2^204 over int: val of five unbounded limbs
spec fn radix51(x0: int, x1: int, x2: int, x3: int, x4: int) -> int {
    x0 + x1 * pow2_51() + x2 * pow2_102() + x3 * pow2_153() + x4 * pow2_204()
}

// MILESTONE (optional: change or delete)
// One row of the schoolbook product: a single limb x times a whole radix-2^51 number.
proof fn lemma_row(x: int, b0: int, b1: int, b2: int, b3: int, b4: int)
    ensures
        x * radix51(b0, b1, b2, b3, b4) == radix51(x * b0, x * b1, x * b2, x * b3, x * b4),
{
    assert(x * (b0 + b1 * pow2_51() + b2 * pow2_102() + b3 * pow2_153() + b4 * pow2_204())
        == x * b0 + (x * b1) * pow2_51() + (x * b2) * pow2_102() + (x * b3) * pow2_153()
            + (x * b4) * pow2_204()) by (nonlinear_arith);
}

// MILESTONE (optional: change or delete)
// The product is the five folded columns (the GOAL's c0 … c4) plus a multiple of p.
proof fn lemma_mul_fold(a0: int, a1: int, a2: int, a3: int, a4: int, b0: int, b1: int, b2: int, b3: int, b4: int)
    ensures
        radix51(a0, a1, a2, a3, a4) * radix51(b0, b1, b2, b3, b4) == radix51(
            a0 * b0 + 19 * (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1),
            a0 * b1 + a1 * b0 + 19 * (a2 * b4 + a3 * b3 + a4 * b2),
            a0 * b2 + a1 * b1 + a2 * b0 + 19 * (a3 * b4 + a4 * b3),
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + 19 * (a4 * b4),
            a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0,
        ) + radix51(a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1, a2 * b4 + a3 * b3 + a4 * b2,
            a3 * b4 + a4 * b3, a4 * b4, 0) * p(),
{
    let v = radix51(b0, b1, b2, b3, b4);
    assert((a0 + a1 * pow2_51() + a2 * pow2_102() + a3 * pow2_153() + a4 * pow2_204()) * v
        == a0 * v + (a1 * v) * pow2_51() + (a2 * v) * pow2_102() + (a3 * v) * pow2_153()
            + (a4 * v) * pow2_204()) by (nonlinear_arith);
    // each row's products a_i * b_j land at literal weights, so the fold by 2^255 = p + 19 is linear
    lemma_row(a0, b0, b1, b2, b3, b4);
    lemma_row(a1, b0, b1, b2, b3, b4);
    lemma_row(a2, b0, b1, b2, b3, b4);
    lemma_row(a3, b0, b1, b2, b3, b4);
    lemma_row(a4, b0, b1, b2, b3, b4);
}

// MILESTONE (optional: change or delete)
fn mul_wide(x: u64, y: u64) -> (r: u128)
    requires
        x < 0x40_0000_0000_0000,  // 2^54
        y < 0x40_0000_0000_0000,
    ensures
        r == x * y,
        r < 0x1000_0000_0000_0000_0000_0000_0000,  // 2^108
{
    // WHY: the solver does not multiply bounds; without this the u128 product "may overflow".
    assert(x * y < 0x1000_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
        requires
            x < 0x40_0000_0000_0000,
            y < 0x40_0000_0000_0000,
    ;
    (x as u128) * (y as u128)
}

proof fn split_limb(x: u128)
    ensures
        x & 0x7_FFFF_FFFF_FFFF < pow2_51(),
        x == (x & 0x7_FFFF_FFFF_FFFF) + (x >> 51) * pow2_51(),
{
    assert(x & 0x7_FFFF_FFFF_FFFF < pow2_51()) by (bit_vector);
    assert(x == (x & 0x7_FFFF_FFFF_FFFF) + (x >> 51) * pow2_51()) by (bit_vector);
}

// MILESTONE (optional: change or delete)
fn weak_reduce(c0: u128, c1: u128, c2: u128, c3: u128, c4: u128) -> (r: [u64; 5])
    requires
        c0 < 0x8_0000_0000_0000_0000_0000_0000_0000,  // 2^115
        c1 < 0x8_0000_0000_0000_0000_0000_0000_0000,
        c2 < 0x8_0000_0000_0000_0000_0000_0000_0000,
        c3 < 0x8_0000_0000_0000_0000_0000_0000_0000,
        c4 < 0x8_0000_0000_0000_0000_0000_0000_0000,
    ensures
        forall|i: int| 0 <= i < 5 ==> r[i] < 0x10_0000_0000_0000,  // 2^52
        val(r) % p() == radix51(c0 as int, c1 as int, c2 as int, c3 as int, c4 as int) % p(),
{
    proof { split_limb(c0); }
    let d1 = c1 + (c0 >> 51);
    proof { split_limb(d1); }
    let d2 = c2 + (d1 >> 51);
    proof { split_limb(d2); }
    let d3 = c3 + (d2 >> 51);
    proof { split_limb(d3); }
    let d4 = c4 + (d3 >> 51);
    proof { split_limb(d4); }
    // the top carry is worth carry * 2^255 = carry * p + 19 * carry
    let carry = d4 >> 51;
    let e0 = (c0 & 0x7_FFFF_FFFF_FFFF) + 19 * carry;
    proof { split_limb(e0); }
    let r = [
        (e0 & 0x7_FFFF_FFFF_FFFF) as u64,
        ((d1 & 0x7_FFFF_FFFF_FFFF) + (e0 >> 51)) as u64,
        (d2 & 0x7_FFFF_FFFF_FFFF) as u64,
        (d3 & 0x7_FFFF_FFFF_FFFF) as u64,
        (d4 & 0x7_FFFF_FFFF_FFFF) as u64,
    ];
    // WHY: val(r) + carry * p is the accumulators' value, linearly once every split is known.
    // Stated as its own step, with the R5 call after it, the % ensures stays far below the rlimit.
    proof {
        assert(p() * (carry as int) + val(r) == radix51(c0 as int, c1 as int, c2 as int, c3 as int, c4 as int));
        lemma_mod_multiples_vanish(carry as int, val(r), p());
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. W1 is lemma_mul_fold on a toy field (two rows, then a fold that needs no step), and W2
    is weak_reduce (a carry chain whose top carry re-enters limb 0 with its factor). R3 is
    mul_wide, R5 the last step of weak_reduce and of fe_mul. Prove the milestones first.
H2. lemma_row: one nonlinear_arith assert with radix51 written out (R1). lemma_mul_fold: let v
    = radix51(b0, …, b4); a nonlinear_arith step for (a0 + a1 * 2^51 + …) * v, then lemma_row
    on a0 … a4 (R2). mul_wide: bound x * y < 2^108 with `requires` naming both bounds (R3).
    weak_reduce: split_limb on c0, d1, d2, d3, d4 and e0, each before its & or >> (R4); then
    the linear assert p() * carry + val(r) == radix51(c0, …, c4) and
    lemma_mod_multiples_vanish with the top carry (R5). fe_mul: the columns with mul_wide,
    weak_reduce, then lemma_mul_fold and lemma_mod_multiples_vanish (R5).
H3. lemma_mul_fold body:
      let v = radix51(b0, b1, b2, b3, b4);
      assert((a0 + a1 * pow2_51() + a2 * pow2_102() + a3 * pow2_153() + a4 * pow2_204()) * v
          == a0 * v + (a1 * v) * pow2_51() + (a2 * v) * pow2_102() + (a3 * v) * pow2_153()
              + (a4 * v) * pow2_204()) by (nonlinear_arith);
      lemma_row(a0, b0, b1, b2, b3, b4); … lemma_row(a4, b0, b1, b2, b3, b4);
    weak_reduce ends:
      proof {
          assert(p() * (carry as int) + val(r) == radix51(c0 as int, c1 as int, c2 as int, c3 as int, c4 as int));
          lemma_mod_multiples_vanish(carry as int, val(r), p());
      }
    fe_mul's proof block, with ai = a[i] as int, bj = b[j] as int:
      lemma_mul_fold(a0, a1, a2, a3, a4, b0, b1, b2, b3, b4);
      let k = radix51(a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1, a2 * b4 + a3 * b3 + a4 * b2,
          a3 * b4 + a4 * b3, a4 * b4, 0);
      lemma_mod_multiples_vanish(k, radix51(c0 as int, c1 as int, c2 as int, c3 as int, c4 as int), p());
*/
