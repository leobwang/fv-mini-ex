// E140 | Does the order cross? | 1-2 min | Side enum, exec match, spec match in ensures, bool <==>, marketable limit order
// GOAL
//   An order book holds resting orders on two sides. best_bid is the highest price a resting buy
//   order will pay, and best_ask is the lowest price a resting sell order will accept (both sides
//   are non-empty). A new limit order has a side (Buy or Sell) and a limit price: the most a buy
//   will pay, the least a sell will accept. Prices are integer ticks (u64), never floats. The
//   order is marketable (it crosses the spread) when it would trade on arrival: a buy when
//   limit >= best_ask, a sell when limit <= best_bid. Return r: true exactly when it crosses.
//   Side is this topic's order side; later problems reuse it.
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · crosses
  1. Read the ensures: a spec match on side. For a Buy it is r <==> limit >= best_ask, for a
     Sell r <==> limit <= best_bid. A buy meets the sellers (the ask side), a sell meets the
     buyers (the bid side).                                                                    R1
  2. The body is one exec match on side, one arm per variant. In each arm the verifier knows
     the variant, so the arm's bool only has to meet that variant's formula.                R2 W1
  3. The <==> asks for both directions, so each arm returns the exact condition, equality
     included: a buy at exactly the best ask trades.                                           R3
  Checkpoints. With the stub's `false`: "postcondition not satisfied" on the ensures. With the
  two arms' comparisons swapped, or with > in place of >= (< in place of <=): the same error.
*/
// BEGIN SPEC
#[derive(Clone, Copy)]
pub enum Side {
    Buy,
    Sell,
}

fn crosses(side: Side, limit: u64, best_bid: u64, best_ask: u64) -> (r: bool)
    ensures
        r <==> match side { Side::Buy => limit >= best_ask, Side::Sell => limit <= best_bid },
// END SPEC
{
    match side {
        Side::Buy => limit >= best_ask,
        Side::Sell => limit <= best_bid,
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The answer depends on the side, and the ensures already says how: a spec match on side (R1).
    Mirror it with an exec match (R2), as W1 does for the thermostat.
H2. A buy compares its limit with best_ask, a sell with best_bid. The <==> pins the result down
    exactly, so the boundary case counts: limit == best_ask crosses for a buy (R3).
H3. match side {
        Side::Buy => limit >= best_ask,
        Side::Sell => limit <= best_bid,
    }
*/
