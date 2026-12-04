// M247 | Fee accrual with remainder carry | 20 min | carry invariant, u128 arithmetic, nonlinear_arith bounds and distributivity, / and % by a literal, narrowing cast, prefixes after push
// GOAL
//   A broker charges bps basis points (1 bp = 1/10_000) of the notional of every fill, in whole
//   cents. fills[j] = (px, qty): px is the price in ticks (one tick = one cent) and qty the number
//   of shares, so the fill's notional is px * qty cents. notional(s) adds up px * qty over the
//   fills s, and sum(s) adds up the numbers s. Return fees, one u64 per fill, in cents, such that
//   for every prefix of i fills the fees charged so far are the exact fee rounded down:
//   sum(fees[0..i)) == floor(bps * notional(fills[0..i)) / 10_000), where v[0..i) is the first i
//   entries of v and floor rounds down to a whole number. So the broker never charges more than
//   the exact fee and never loses a whole cent. Rounding each fill on its own would lose just under
//   a cent on almost every fill: carry the remainder of the division to the next fill.
//
// GUIDE
//   Entries R1–R7 and a worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · accrue
  1. State: fees, a new Vec; carry: u128 (start 0), the part of the exact fee not charged yet, in
     units of 1/10_000 cent. One loop: for i in 0..fills.len().                               W1
  2. Invariants: W1's three, plus two that W1 does not have (the restated bound and the prefix
     forall).
       bps <= 10_000                       restated from `requires` (loop isolation, as in M037)
       fees.len() == i                     where the next push lands                           W1
       carry < 10_000                      the carry is less than one cent                     W1
       sum(fees@) * 10_000 + carry == …    the cents charged so far, in 1/10_000 cent, plus the
                                           carry, are exactly bps times the notional of the
                                           first i fills                                      W1
       every prefix so far is right:  forall|k: int| 0 <= k <= i ==> …  (the second ensures,
                                           with fills.len() replaced by i)                     R7
  3. Body, exec code, all in u128: read (px, qty) from fills[i]; pq = px * qty after a bound on
     the product (R1); t = carry + bps * pq after a bound that needs bps <= 10_000 passed in (R2);
     fee = t / 10_000 narrowed to u64 (R5: it fits, since carry < 10_000 and bps <= 10_000);
     carry = t % 10_000 (R4). Name the old contents with `let ghost before = fees@;`, then push
     the fee.                                                                         R1 R2 R4 R5
  4. Proof steps after the push: unfold notional one fill (R6); split bps * (old notional + pq)
     into two products (R3); R7's step: every old prefix of fees is still a prefix, with the
     #[trigger] on the new side (its case k = i also lets sum(fees@) unfold one fee, so R7's
     second step, fees@.drop_last() =~= before, is optional here: it does no harm and makes the
     unfolding explicit); the prefix of length i + 1 is all of fees (W1's step after its loop,
     used here inside the loop).                                                        R6 R3 R7
  5. After the loop the invariants at i = fills.len() are the postconditions: nothing to add.
  Checkpoints. Without the R3 step: "invariant not satisfied at end of loop body" on the carry
  invariant and on the prefix invariant. Without the R1 bound: "possible arithmetic
  underflow/overflow" on (px as u128) * (qty as u128) and on carry + (bps as u128) * pq,
  ✘ clip(u128, px) * clip(u128, qty) < 340282366920938463463374607431768211456. Without the
  #[trigger] in the R7 step: "invariant not satisfied at end of loop body" on the prefix
  invariant. Without that #[trigger] and also without the drop_last step: the same error on the
  carry invariant too (the triggered forall at k = i already gives fees@.subrange(0, i) =~=
  before, which is fees@.drop_last(), so either step alone lets sum(fees@) unfold). Without
  `carry < 10_000` in the invariant: "possible arithmetic underflow/overflow" on
  carry + (bps as u128) * pq, ✘ tmp% + clip(u128, clip(u128, bps) * pq) <
  340282366920938463463374607431768211456. With each fill rounded on its own
  (t = (bps as u128) * pq, the carry dropped): "invariant not satisfied at end of loop body" on
  the carry invariant and on the prefix invariant.
*/
// BEGIN SPEC
spec fn notional(s: Seq<(u32, u32)>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { notional(s.drop_last()) + s.last().0 * s.last().1 }
}

spec fn sum(s: Seq<u64>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

fn accrue(fills: &Vec<(u32, u32)>, bps: u64) -> (fees: Vec<u64>)
    requires
        bps <= 10_000,
    ensures
        fees.len() == fills.len(),
        forall|i: int| 0 <= i <= fills.len() ==>
            sum(fees@.subrange(0, i)) == bps * notional(fills@.subrange(0, i)) / 10_000,
// END SPEC
{
    let mut fees: Vec<u64> = Vec::new();
    // WHY: the exact fee not charged yet, in 1/10_000 cent. A running exact total instead,
    // bps * notional, can pass 2^128 (bps <= 10_000 times up to 2^64 fills of up to 2^64 cents
    // each, about 2^141).
    let mut carry: u128 = 0;
    for i in 0..fills.len()
        invariant
            bps <= 10_000,
            fees.len() == i,
            carry < 10_000,
            sum(fees@) * 10_000 + carry == bps * notional(fills@.subrange(0, i as int)),
            forall|k: int| 0 <= k <= i ==>
                sum(fees@.subrange(0, k)) == bps * notional(fills@.subrange(0, k)) / 10_000,
    {
        let (px, qty) = fills[i];
        // WHY: the verifier does not multiply bounds; a product of two variables needs nonlinear_arith.
        assert(px * qty <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith);
        let pq: u128 = (px as u128) * (qty as u128);
        assert(bps * pq <= 10_000 * pq) by (nonlinear_arith) requires bps <= 10_000;
        let t: u128 = carry + (bps as u128) * pq;
        // WHY: t / 10_000 <= pq < 2^64 because carry < 10_000, so the narrowing cast keeps the value.
        let fee: u64 = (t / 10_000) as u64;
        carry = t % 10_000;
        let ghost before = fees@;
        fees.push(fee);
        assert(fills@.subrange(0, i + 1).drop_last() =~= fills@.subrange(0, i as int));
        assert(bps * (notional(fills@.subrange(0, i as int)) + pq)
            == bps * notional(fills@.subrange(0, i as int)) + bps * pq) by (nonlinear_arith);
        assert forall|k: int| 0 <= k <= i implies #[trigger] fees@.subrange(0, k) =~= before.subrange(0, k) by {}
        // WHY (optional): lets sum(fees@) unfold one fee for the carry invariant. The forall above
        // at k = i implies it too (fees@.drop_last() is fees@.subrange(0, i)), but only with its
        // #[trigger]; this line makes the unfolding explicit.
        assert(fees@.drop_last() =~= before);
        assert(fees@.subrange(0, i + 1) =~= fees@);
    }
    fees
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep the part of the exact fee you have not charged yet: W1's carry invariant, with the
    milliseconds replaced by bps * notional (in 1/10_000 cent). The second ensures also needs its
    own invariant over every prefix, kept across the push by R7.
H2. Invariants: bps <= 10_000, fees.len() == i, carry < 10_000, sum(fees@) * 10_000 + carry ==
    bps * notional(first i fills), and the prefix forall. Body in u128 with a nonlinear bound
    before each product of two variables (R1, R2); fee = t / 10_000 and carry = t % 10_000 (R4).
    After the push: unfold notional (R6), distribute bps (R3), old prefixes with #[trigger] on
    the new side (R7; its drop_last step is optional here), and the full prefix
    fees@.subrange(0, i + 1) (W1's last step).
H3. assert(px * qty <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith);
    assert(bps * pq <= 10_000 * pq) by (nonlinear_arith) requires bps <= 10_000;
    after the push:
    assert(bps * (notional(fills@.subrange(0, i as int)) + pq)
        == bps * notional(fills@.subrange(0, i as int)) + bps * pq) by (nonlinear_arith);
    assert forall|k: int| 0 <= k <= i implies #[trigger] fees@.subrange(0, k) =~= before.subrange(0, k) by {}
    assert(fees@.drop_last() =~= before);   // optional: the triggered forall at k = i implies it
    assert(fees@.subrange(0, i + 1) =~= fees@);
*/
