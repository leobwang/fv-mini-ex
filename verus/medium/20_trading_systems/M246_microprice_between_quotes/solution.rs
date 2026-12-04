// M246 | Microprice lies between bid and ask | 15-20 min | u128 accumulation, nonlinear_arith, lemma_div_is_ordered, lemma_div_multiples_vanish, narrowing cast proved to fit
// GOAL
//   A top-of-book quote has a bid price bid and an ask price ask (bid <= ask), both in ticks
//   (whole multiples of the venue's price increment), and bid_qty and ask_qty, the shares resting
//   at each. Its microprice is the size-weighted mid, rounded down (floor, over int):
//     (bid * ask_qty + ask * bid_qty) / (bid_qty + ask_qty)
//   Each price is weighted by the OTHER side's size, so a larger bid queue pulls it toward the
//   ask. microprice returns it as a u64 and proves bid <= m <= ask, which a system that publishes
//   quotes relies on. All four inputs are at most 0xFFFF_FFFF (2^32 - 1), and the quote is not
//   empty (bid_qty + ask_qty > 0). The numerator can reach about 2^65, past u64. Banned: the
//   `nonlinear` attribute (#[verifier::nonlinear]), which turns on nonlinear reasoning for the
//   whole function and proves it with no steps written. The division step may be proved either
//   way: with the vstd lemmas lemma_div_is_ordered and lemma_div_multiples_vanish (R3, R4, the
//   route the guide teaches) or with one nonlinear_arith assert whose requires state every fact
//   it uses (R3's probe). Both are accepted.
// BANNED: nonlinear
//
// GUIDE
//   Entries R1–R5 and a worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_div_is_ordered, lemma_div_multiples_vanish};

verus! {

/* SKELETON · microprice
  1. Bound each product, bid * ask_qty and ask * bid_qty, by 0xFFFF_FFFF * 0xFFFF_FFFF: one
     nonlinear_arith assert per product, above the exec code that multiplies.                 R1
  2. The numerator num = bid * ask_qty + ask * bid_qty in u128: once step 1 bounds them, each
     product fits in u64, but their sum does not. The denominator den = bid_qty + ask_qty in
     u128 too, then q = num / den.                                                            R1
  3. The two ends of the bound, each as an inequality between num and den times one price:
     den * bid is at most num, and num is at most den * ask. Neither is linear, so each is a
     nonlinear_arith assert whose requires state bid <= ask and what num and den are: the
     assert sees nothing else.                                                                 R2
  4. Divide both inequalities by den (R3). Then (den * bid) / den is bid and (den * ask) / den
     is ask (R4). Or replace steps 3-4 together with one nonlinear_arith assert on bid <= q <= ask
     (R3's probe): its requires must then also say what q is, and den > 0.               R3 R4 W1
  5. Return q as u64: the cast keeps q's value once q <= ask is known (step 4).                R5
  Checkpoints. Without the assert for bid * ask_qty: "possible arithmetic underflow/overflow"
  twice on the numerator line, at (bid as u128) * (ask_qty as u128) and at the whole sum, ✘
  tmp% + clip(u128, clip(u128, ask) * clip(u128, bid_qty)) < 340282366920938463463374607431768211456
  (tmp% is the first product, clip(u128, x) is x as u128). Without either call for the ask end
  (step 4): "postcondition not satisfied" on both ensures, since the cast's value is unknown.
  Without the two calls for the bid end: "postcondition not satisfied" on bid <= m <= ask only.
  Without den == bid_qty + ask_qty in the requires of the den * bid assert: "assertion failed"
  on that assert.
*/
// BEGIN SPEC
fn microprice(bid: u64, ask: u64, bid_qty: u64, ask_qty: u64) -> (m: u64)
    requires
        bid <= ask,
        bid <= 0xFFFF_FFFF,
        ask <= 0xFFFF_FFFF,
        bid_qty <= 0xFFFF_FFFF,
        ask_qty <= 0xFFFF_FFFF,
        bid_qty + ask_qty > 0,
    ensures
        m == (bid * ask_qty + ask * bid_qty) / (bid_qty + ask_qty),
        bid <= m <= ask,
// END SPEC
{
    // WHY: the verifier does not multiply bounds: each exec product of two variables needs a
    // bound proved by nonlinear_arith first, or its overflow check fails.
    assert(bid * ask_qty <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith)
        requires bid <= 0xFFFF_FFFF, ask_qty <= 0xFFFF_FFFF;
    assert(ask * bid_qty <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith)
        requires ask <= 0xFFFF_FFFF, bid_qty <= 0xFFFF_FFFF;
    let num: u128 = (bid as u128) * (ask_qty as u128) + (ask as u128) * (bid_qty as u128);
    let den: u128 = bid_qty as u128 + ask_qty as u128;
    let q: u128 = num / den;
    proof {
        // WHY: a nonlinear_arith assert sees only its own requires: say what num and den are.
        assert(den * bid <= num) by (nonlinear_arith)
            requires bid <= ask, den == bid_qty + ask_qty, num == bid * ask_qty + ask * bid_qty;
        assert(num <= den * ask) by (nonlinear_arith)
            requires bid <= ask, den == bid_qty + ask_qty, num == bid * ask_qty + ask * bid_qty;
        lemma_div_is_ordered(den * bid, num as int, den as int);
        lemma_div_is_ordered(num as int, den * ask, den as int);
        // WHY: the ensures reads (d * x) / d == x, so (den * bid) / den is bid. Writing the
        // products den * x, the lemma's order, is the safe habit (R4's probe).
        lemma_div_multiples_vanish(bid as int, den as int);
        lemma_div_multiples_vanish(ask as int, den as int);
    }
    // WHY: q <= ask is known now, so the narrowing cast keeps q's value.
    q as u64
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three things the verifier does not do alone: bound a product of two variables (R1), compare
    products (R2), and divide an inequality by a variable (R3, R4). W1 does all three for one
    end of a bound; the microprice needs both ends.
H2. Bound both products (R1) and compute in u128. In a proof block: den * bid <= num and
    num <= den * ask by nonlinear_arith (R2), then lemma_div_is_ordered on each (R3) and
    lemma_div_multiples_vanish for bid and for ask (R4). Then q <= ask, so q as u64 == q (R5).
H3. assert(den * bid <= num) by (nonlinear_arith)
        requires bid <= ask, den == bid_qty + ask_qty, num == bid * ask_qty + ask * bid_qty;
    (and the same for num <= den * ask), then
    lemma_div_is_ordered(den * bid, num as int, den as int);
    lemma_div_is_ordered(num as int, den * ask, den as int);
    lemma_div_multiples_vanish(bid as int, den as int);
    lemma_div_multiples_vanish(ask as int, den as int);
*/
