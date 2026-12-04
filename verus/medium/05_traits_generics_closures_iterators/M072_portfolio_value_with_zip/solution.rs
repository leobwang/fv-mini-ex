// M072 | Mark-to-market with zip | 10-15 min | std iterator zip, for p in it, it.index@, two-sequence recursive spec, subrange, by (nonlinear_arith), overflow bound
// GOAL
//   Mark a long-only portfolio to market: return value(qty, px), the sum of qty[i] * px[i] over all
//   positions i (qty[i]: u16 lots, px[i]: u16 ticks per lot), as a u64. Loop over the pairs with
//   `for p in it: qty.iter().zip(px.iter())`; an index loop also verifies, but teaches nothing.
//
// GUIDE
//   Entries R1–R4 and W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · portfolio_value
  1. A running total t: u64 from 0, and one loop over the pairs:
     for p in it: qty.iter().zip(px.iter()). In the body *p.0 == qty@[it.index@] and
     *p.1 == px@[it.index@] arrive by themselves.                                             R1
  2. Invariants, all through the ghost position it.index@ (no `decreases`, no
     `it.index@ <= …` invariant: the loop brings those):
       the length bound of the `requires`, restated: step 3's addition stands on it (the
         equal lengths need no restating: the body does not use them)                         W1
       t is the value of the scanned pairs: value over qty@ and px@, each cut with
         subrange(0, it.index@), the same cut on both                                     R2, W1
       a bound on t, linear in it.index@, so that adding one more product cannot
         overflow: its constant is the largest value one product can take (work it out)       W1
  3. Body: widen *p.0 and *p.1 to u64; bound their product with one by (nonlinear_arith)
     step (R4); unfold value one position, which takes one =~= per sequence (R3); then add
     the product to t.                                                                    R3, R4
  4. After the loop the `requires` are known again and the scanned prefixes have length
     qty.len(): one =~= per sequence turns each subrange into the whole sequence.             W1
  Checkpoints. Without the R4 step: "possible arithmetic underflow/overflow" at the product,
  with ✘ `a * b < 18446744073709551616` (a, b: your widened names), and "invariant not
  satisfied at end of loop body" on the bound on t; stated on the u64s a, b and without its
  `requires`: "assertion failed" on the step itself. Without one of the two R3 asserts:
  "invariant not satisfied at end of loop body" on the value invariant. Without the bound on
  t, or without the restated length bound: "possible arithmetic underflow/overflow" at
  `t + …`, with ✘ `tmp% + clip(u64, …) < 18446744073709551616`. Without one of the two
  closing =~=: "postcondition not satisfied" on `r == value(qty@, px@)`.
*/
// BEGIN SPEC
spec fn value(qty: Seq<u16>, px: Seq<u16>) -> int
    decreases qty.len(),
{
    if qty.len() == 0 { 0 } else { value(qty.drop_last(), px.drop_last()) + qty.last() * px.last() }
}

fn portfolio_value(qty: &Vec<u16>, px: &Vec<u16>) -> (r: u64)
    requires
        qty.len() == px.len() <= 1000,
    ensures
        r == value(qty@, px@),
// END SPEC
{
    let mut t: u64 = 0;
    for p in it: qty.iter().zip(px.iter())
        invariant
            qty.len() <= 1000,  // WHY: the body forgets the `requires`; t + a * b needs the bound
            t == value(qty@.subrange(0, it.index@), px@.subrange(0, it.index@)),
            t <= it.index@ * 0xFFFE_0001,  // WHY: 0xFFFE_0001 == (2^16 - 1)^2, the largest product
    {
        let a = *p.0 as u64;
        let b = *p.1 as u64;
        // WHY: the verifier never bounds a product of two variables by itself
        assert(a * b <= 0xFFFE_0001) by (nonlinear_arith)
            requires
                a <= 0xFFFF,
                b <= 0xFFFF,
        ;
        assert(qty@.subrange(0, it.index@ + 1).drop_last() =~= qty@.subrange(0, it.index@));
        assert(px@.subrange(0, it.index@ + 1).drop_last() =~= px@.subrange(0, it.index@));
        t = t + a * b;
    }
    assert(qty@.subrange(0, qty.len() as int) =~= qty@);
    assert(px@.subrange(0, px.len() as int) =~= px@);
    t
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep a running total t and add (*p.0 as u64) * (*p.1 as u64) on each pass of the zip loop
    (R1). The invariant says t is the value of the pairs scanned so far (R2, W1).
H2. Invariants: the restated length bound; t == value of qty@ and px@ both cut at it.index@; and
    t <= it.index@ * K with K the largest product (W1). In the body: a by (nonlinear_arith) step
    for the product (R4) and one drop_last =~= per sequence (R3). After the loop: one
    subrange(0, len) =~= per sequence (W1).
H3. invariant qty.len() <= 1000,
        t == value(qty@.subrange(0, it.index@), px@.subrange(0, it.index@)),
        t <= it.index@ * 0xFFFE_0001,
    body: let a = *p.0 as u64; let b = *p.1 as u64;
          assert(a * b <= 0xFFFE_0001) by (nonlinear_arith) requires a <= 0xFFFF, b <= 0xFFFF;
          assert(qty@.subrange(0, it.index@ + 1).drop_last() =~= qty@.subrange(0, it.index@));
          (the same for px@), then t = t + a * b;
*/
