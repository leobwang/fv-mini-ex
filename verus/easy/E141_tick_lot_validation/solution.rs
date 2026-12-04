// E141 | Tick and lot validation | 1-2 min | venue price and size grids, % by a variable divisor, && of venue rules, bool <==> ensures
// GOAL
//   A venue accepts a new order only on its price and size grids. A price px is an integer in
//   units of $0.0001 (ITCH's four implied decimals); the tick, tick > 0, is the minimum price
//   increment in the same units (tick = 100 is a one-cent tick). A quantity qty is an integer
//   number of shares; the lot, lot > 0, is the minimum quantity increment (100 shares for a
//   round lot), and max_qty is the largest order the venue accepts. Return true exactly when
//   px > 0, px is a multiple of tick, qty > 0, qty is a multiple of lot, and qty <= max_qty.
//
// GUIDE
//   Entries R1–R2 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · valid_order
  1. One bool expression per venue rule, all on u64:                                         W1
       price:    px > 0, and px on the tick grid: px % tick == 0                              R1
       quantity: qty > 0, qty on the lot grid (the same test with lot), qty <= max_qty        R1
     The `requires` put tick > 0 and lot > 0 in the context, so neither `%` can divide by
     zero, and no rule has to guard another.                                                  R1
  2. Join the five rules with `&&` and return the result. It must be true exactly when every
     rule holds, so no rule may be missing, and none may be stricter than the GOAL says.      R2
  Checkpoints. Without one rule (qty > 0, say): "postcondition not satisfied" on the `<==>`
  clause. With `qty < max_qty` instead of `qty <= max_qty`: the same error.
*/
// BEGIN SPEC
fn valid_order(px: u64, qty: u64, tick: u64, lot: u64, max_qty: u64) -> (r: bool)
    requires
        tick > 0,
        lot > 0,
    ensures
        r <==> (px > 0 && px % tick == 0 && qty > 0 && qty % lot == 0 && qty <= max_qty),
// END SPEC
{
    px > 0 && px % tick == 0 && qty > 0 && qty % lot == 0 && qty <= max_qty
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. There are five venue rules, and each one is a single bool expression on the arguments (W1).
    "On the grid" is a remainder test, and the `requires` make its divisor nonzero (R1).
H2. Join the five with `&&`. The `<==>` postcondition checks both directions, so a missing
    rule (says yes wrongly) and a stricter one (says no wrongly) both fail it (R2).
H3. px > 0 && px % tick == 0 && qty > 0 && qty % lot == 0 && qty <= max_qty
*/
