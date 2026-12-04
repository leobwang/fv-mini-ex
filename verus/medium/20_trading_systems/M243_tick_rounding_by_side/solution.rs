// M243 | Round a limit price to ticks, by side | 10-15 min | exec / and % by a variable, lemma_fundamental_div_mod, lemma_mod_multiples_basic, lemma_mul_is_commutative, lemma_mul_is_distributive_add_other_way, exec product overflow, rounding by side
// GOAL
//   A client's limit price px is the most a buy will pay, or the least a sell will accept, in
//   price units of $0.0001 (u64, at most 0xFFFF_FFFF: a price field of Nasdaq TotalView-ITCH,
//   Nasdaq's market-data feed, is a 4-byte unsigned integer in these units). The venue takes
//   only prices on its tick grid: whole multiples of the tick size tick, with
//   0 < tick <= 0xFFFF_FFFF, in the same units (tick = 100 is a one-cent tick). Return p, the
//   price to send, in the same units: on the grid (p % tick == 0), and rounded so that the
//   client's limit is never crossed:
//     Buy   rounds down:  p <= px < p + tick    (the largest grid price <= px: never pay more)
//     Sell  rounds up:    px <= p < px + tick   (the smallest grid price >= px: never sell for less)
//   Side, defined below, is Buy or Sell. The ensures are over int (spec arithmetic). Together
//   they pin p exactly, so a price already on the grid is sent unchanged (p == px).
//
// GUIDE
//   Entries R1–R4 and a worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · round_to_tick
  1. The quotient and the remainder, q = px / tick and r = px % tick, as u64. The `requires`
     makes tick nonzero, so neither divides by zero. About them the verifier knows bounds only
     (q <= px, r < tick), not that they rebuild px.                                          R1
  2. In a proof block, call vstd::arithmetic::div_mod::lemma_fundamental_div_mod on px and
     tick as int. Afterwards px == tick * q + r is known, with the product in that order.    R1
  3. match side. Buy returns q * tick. Sell returns q * tick when r == 0 (px is on the grid),
     and (q + 1) * tick otherwise. q + 1 cannot overflow (q <= px <= 0xFFFF_FFFF), but each
     exec product has an overflow goal, and the ensures ask p % tick == 0.
  4. For q * tick, in the same proof block: the % fact comes from
     vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q as int, tick as int), which names
     q * tick (R2). Step 2 named tick * q: relate the two orders with
     vstd::arithmetic::mul::lemma_mul_is_commutative (R3). Whether the solver needs that call
     depends on the code around it, not on a fixed rule: here the Buy arm does.          R2 R3 W1
  5. For (q + 1) * tick, in a proof block in the r != 0 branch: expand the product with
     vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way (R4), so that steps 2 and 4
     bound it, and get its % fact from R2 on q + 1. W1 does not show this step.             R4 R2
  Checkpoints. Without the step 2 lemma: "possible arithmetic underflow/overflow" on the Buy arm's
  q * tick, ✘ q * tick < 18446744073709551616, and "postcondition not satisfied" on the Buy
  clause. Without R3: the same overflow error only (the solver relates the orders by itself in
  the Sell arms). Without step 4's R2 call: "postcondition not satisfied" on p % tick == 0,
  ✘ p % old(tick) == 0. Without R4: "possible arithmetic underflow/overflow" on (q + 1) * tick,
  ✘ clip(u64, q + 1) * tick < 18446744073709551616, and "postcondition not satisfied" on the
  Sell clause. Without step 5's R2 call: "postcondition not satisfied" on p % tick == 0.
*/
// BEGIN SPEC
#[derive(Clone, Copy)]
pub enum Side {
    Buy,
    Sell,
}

fn round_to_tick(px: u64, tick: u64, side: Side) -> (p: u64)
    requires
        0 < tick <= 0xFFFF_FFFF,
        px <= 0xFFFF_FFFF,
    ensures
        p % tick == 0,
        side == Side::Buy ==> p <= px < p + tick,
        side == Side::Sell ==> px <= p < px + tick,
// END SPEC
{
    let q = px / tick;
    let r = px % tick;
    proof {
        // WHY: exec / and % by a variable give only bounds; this gives px == tick * q + r.
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(px as int, tick as int);
        // WHY: the line above names tick * q, the code and the line below q * tick.
        vstd::arithmetic::mul::lemma_mul_is_commutative(q as int, tick as int);
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q as int, tick as int);
    }
    match side {
        Side::Buy => q * tick,
        Side::Sell => {
            if r == 0 {
                q * tick
            } else {
                proof {
                    // WHY: (q + 1) * tick is one more term until expanded into q * tick + tick.
                    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(tick as int, q as int, 1);
                    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q + 1, tick as int);
                }
                (q + 1) * tick
            }
        },
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The grid prices around px are q * tick and (q + 1) * tick, with q = px / tick. Every fact the
    ensures need comes from a vstd lemma about exact terms: px == tick * q + px % tick (R1), a
    multiple's remainder (R2), and the expansion of (q + 1) * tick (R4).
H2. Where two lemmas name one product in different orders, relate them (R3); W1 does exactly that
    for one product. The Buy arm and the Sell arm with r == 0 return q * tick: R1, R3 and R2 on q
    cover them. The Sell arm with r != 0 returns (q + 1) * tick: R4, then R2 on q + 1.
H3. After `let q = px / tick; let r = px % tick;`:
      proof {
          vstd::arithmetic::div_mod::lemma_fundamental_div_mod(px as int, tick as int);
          vstd::arithmetic::mul::lemma_mul_is_commutative(q as int, tick as int);
          vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q as int, tick as int);
      }
    and in the r != 0 branch, before (q + 1) * tick:
      proof {
          vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(tick as int, q as int, 1);
          vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q + 1, tick as int);
      }
*/
