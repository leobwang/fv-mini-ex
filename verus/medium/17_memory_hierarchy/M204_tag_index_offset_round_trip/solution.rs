// M204 | Tag, index, offset round trip | 15-20 min | vstd::bits shift and mask lemmas, pow2, div/mod lemmas, nonlinear_arith, address fields
// GOAL
//   A set-associative cache with lines of 2^ob bytes and 2^ib sets cuts a byte address a into three
//   fields: off = a mod 2^ob (the byte within its line), idx = (a div 2^ob) mod 2^ib (the set) and
//   tag = a div 2^(ob+ib) (stored beside the line to identify it). For 64-byte lines and 64 sets,
//   ob = ib = 6. pow2(n) is vstd's 2^n on nat; off_of, idx_of, tag_of and addr_of (the address
//   rebuilt from the fields, tag * 2^(ob+ib) + idx * 2^ob + off) are frozen below.
//   1. mask (2^n - 1, vstd's spec fn low_bits_mask(n)) and split are given as frozen shift-and-mask
//      code: fill their proof { } blocks so the verifier accepts their ensures.
//   2. join_split: rebuilding an address from its fields gives back the address.
//   3. split_join: splitting a rebuilt address gives back the fields, when idx < 2^ib, off < 2^ob.
//
// GUIDE
//   Entries R1–R8: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below with a hole has a SKELETON: the order in which those entries are used.
//   In mask and split the hole is the inside of the proof { } block: only ghost code goes there.

use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma_pow2_pos, lemma_pow2_adds};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_breakdown};
use vstd::bits::{low_bits_mask, lemma_u64_pow2_no_overflow, lemma_u64_shl_is_mul, lemma_u64_shr_is_div, lemma_u64_low_bits_mask_is_mod};

verus! {

// BEGIN SPEC
pub open spec fn off_of(a: nat, ob: nat) -> nat {
    a % pow2(ob)
}

pub open spec fn idx_of(a: nat, ob: nat, ib: nat) -> nat {
    (a / pow2(ob)) % pow2(ib)
}

pub open spec fn tag_of(a: nat, ob: nat, ib: nat) -> nat {
    a / pow2(ob + ib)
}

pub open spec fn addr_of(tag: nat, idx: nat, off: nat, ob: nat, ib: nat) -> nat {
    tag * pow2(ob + ib) + idx * pow2(ob) + off
}
// END SPEC

/* SKELETON · mask
  1. Make 1u64 << n equal pow2(n), so the ensures holds and the - 1 cannot underflow:         R2
     first the lemma that pow2(n) fits in a u64, then the shift-left lemma (that order).
  Checkpoints. Without the fit call: "precondition not satisfied" at the shift-left lemma, and
  "possible arithmetic underflow/overflow" on the - 1. Without the shift-left lemma:
  "postcondition not satisfied" and the same underflow.
*/
// BEGIN SPEC
fn mask(n: u64) -> (m: u64)
    requires
        n < 64,
    ensures
        m == low_bits_mask(n as nat),
{
    proof {
// END SPEC
        // WHY: lemma_u64_shl_is_mul requires 1 * pow2(n) <= u64::MAX, which this lemma gives.
        lemma_u64_pow2_no_overflow(n as nat);
        lemma_u64_shl_is_mul(1u64, n);
// BEGIN SPEC
    }
    (1u64 << n) - 1
}
// END SPEC

/* SKELETON · split
  The four operations above the proof block each need their vstd lemma, in any order:
  1. each >> is a division by pow2; the shift argument is a u64                            R1
  2. each & with a mask is a mod by pow2(n) as u64                                         R3
  3. that cast is exact only when pow2(n) fits in a u64: one fit call per mask width        R3
  Checkpoints. Without the R1 call for a >> (ob + ib): "postcondition not satisfied" on the tag
  clause. Without the fit call for ob: "postcondition not satisfied" on the off clause.
*/
// BEGIN SPEC
fn split(a: u64, ob: u64, ib: u64) -> (r: (u64, u64, u64))
    requires
        ob + ib < 64,
    ensures
        r.0 == tag_of(a as nat, ob as nat, ib as nat),
        r.1 == idx_of(a as nat, ob as nat, ib as nat),
        r.2 == off_of(a as nat, ob as nat),
{
    let off = a & mask(ob);
    let line = a >> ob;
    let idx = line & mask(ib);
    let tag = a >> (ob + ib);
    proof {
// END SPEC
        // WHY: the mask lemma says x % (pow2(n) as u64); the fit calls make the cast exact.
        lemma_u64_pow2_no_overflow(ob as nat);
        lemma_u64_pow2_no_overflow(ib as nat);
        lemma_u64_low_bits_mask_is_mod(a, ob as nat);
        lemma_u64_shr_is_div(a, ob);
        lemma_u64_low_bits_mask_is_mod(line, ib as nat);
        lemma_u64_shr_is_div(a, (ob + ib) as u64);
// BEGIN SPEC
    }
    (tag, idx, off)
}
// END SPEC

/* SKELETON · join_split
  Write P = pow2(ob), Q = pow2(ib). The fields satisfy two division equations:
       a % (P * Q) == P * idx + off           (cut the low ob + ib bits at ob)
       a == (P * Q) * tag + a % (P * Q)       (cut a at ob + ib)
  1. Make P and Q positive, and pow2(ob + ib) equal P * Q.                                   R4
  2. The first equation, then the second: one vstd lemma call each.                          R5
  3. The first lemma writes P * idx; addr_of writes idx * P. Assert the swap.                R6
  Checkpoints. Without the R6 swap: "postcondition not satisfied". Without a positivity call:
  "precondition not satisfied" at the first R5 call. Without the second R5 call:
  "postcondition not satisfied".
*/
// BEGIN SPEC
proof fn join_split(a: nat, ob: nat, ib: nat)
    ensures
        addr_of(tag_of(a, ob, ib), idx_of(a, ob, ib), off_of(a, ob), ob, ib) == a,
// END SPEC
{
    lemma_pow2_pos(ob);
    lemma_pow2_pos(ib);
    lemma_pow2_adds(ob, ib);
    lemma_breakdown(a as int, pow2(ob) as int, pow2(ib) as int);
    lemma_fundamental_div_mod(a as int, pow2(ob + ib) as int);
    // WHY: lemma_breakdown writes pow2(ob) * idx; addr_of writes idx * pow2(ob).
    assert(pow2(ob) * idx_of(a, ob, ib) == idx_of(a, ob, ib) * pow2(ob)) by (nonlinear_arith);
}

/* SKELETON · split_join
  Write P = pow2(ob), Q = pow2(ib), a = addr_of(tag, idx, off, ob, ib). Each field comes from
  "quotient and remainder are unique" (R8), once per division:
  1. pow2(ob + ib) == P * Q.                                                                 R4
  2. The low part fits: idx * P + off < P * Q (nonlinear).                                   R7
  3. Divide a by P * Q: quotient tag, remainder idx * P + off.                     tag       R8
  4. Regroup a as (tag * Q + idx) * P + off (nonlinear).                                     R7
  5. Divide a by P: quotient tag * Q + idx, remainder off.                         off       R8
  6. Divide tag * Q + idx by Q: quotient tag, remainder idx.                       idx       R8
  Checkpoints. Without step 2: "precondition not satisfied" at the step-3 call. Without step 4:
  "precondition not satisfied" at the step-5 call. Without step 6: "postcondition not
  satisfied" on the idx clause.
*/
// BEGIN SPEC
proof fn split_join(tag: nat, idx: nat, off: nat, ob: nat, ib: nat)
    requires
        idx < pow2(ib),
        off < pow2(ob),
    ensures
        tag_of(addr_of(tag, idx, off, ob, ib), ob, ib) == tag,
        idx_of(addr_of(tag, idx, off, ob, ib), ob, ib) == idx,
        off_of(addr_of(tag, idx, off, ob, ib), ob) == off,
// END SPEC
{
    let p = pow2(ob);
    let q = pow2(ib);
    let a = addr_of(tag, idx, off, ob, ib);
    lemma_pow2_adds(ob, ib);
    assert(idx * p + off < p * q) by (nonlinear_arith) requires idx < q, off < p;
    lemma_fundamental_div_mod_converse(a as int, (p * q) as int, tag as int, (idx * p + off) as int);
    assert(a == (tag * q + idx) * p + off) by (nonlinear_arith)
        requires a == tag * (p * q) + idx * p + off;
    lemma_fundamental_div_mod_converse(a as int, p as int, (tag * q + idx) as int, off as int);
    lemma_fundamental_div_mod_converse((tag * q + idx) as int, q as int, tag as int, idx as int);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every operator needs its vstd lemma: >> (R1), << (R2), & with a mask (R3). The round trips
    are division facts with a variable divisor P = pow2(ob): vstd::arithmetic::div_mod has them
    (R5, R8), once pow2 is positive and pow2(ob + ib) is a product (R4).
H2. split: two lemma_u64_shr_is_div calls, two lemma_u64_low_bits_mask_is_mod calls, and
    lemma_u64_pow2_no_overflow once per mask width (R1, R3). join_split: lemma_breakdown cuts
    a % (P * Q) at P, lemma_fundamental_div_mod cuts a at P * Q (R5). split_join:
    lemma_fundamental_div_mod_converse three times (R8), after two by (nonlinear_arith) facts (R7).
H3. split: the second mask is applied to line, not a: lemma_u64_low_bits_mask_is_mod(line, ib as nat);
      the tag shift is a computed u64: lemma_u64_shr_is_div(a, (ob + ib) as u64);
    join_split: lemma_breakdown(a as int, pow2(ob) as int, pow2(ib) as int), then the swap
      assert(pow2(ob) * idx_of(a, ob, ib) == idx_of(a, ob, ib) * pow2(ob)) by (nonlinear_arith);
    split_join (p, q for P, Q): the division by p needs a regrouped a:
      assert(a == (tag * q + idx) * p + off) by (nonlinear_arith)
          requires a == tag * (p * q) + idx * p + off;
      lemma_fundamental_div_mod_converse(a as int, p as int, (tag * q + idx) as int, off as int);
*/
