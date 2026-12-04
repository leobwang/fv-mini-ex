// M244 | Fat-finger gate: size, price band, notional | 5-10 min | Result with an error enum, check priority by early return, absolute distance without underflow, nonlinear_arith fit, pre-trade risk check
// GOAL
//   A pre-trade "fat-finger" check stops a mistyped order before it reaches the exchange.
//   gate(px, qty, ref_px, band_bps, max_qty, max_notional) checks a new order with limit price px
//   (the worst price the order accepts) and size qty, against a reference price ref_px (the
//   current market price, e.g. the last trade or the mid-quote). Prices are integer ticks (a tick
//   is the smallest price step the exchange allows), qty is in shares. It returns Ok(()) when
//   every check passes, and otherwise Err(the reason of the FIRST failing check), in this order:
//     Size      qty == 0 or qty > max_qty;
//     Band      px is more than band_bps basis points (1 bp = 1/10_000) away from ref_px:
//               dist(px, ref_px) * 10_000 > band_bps * ref_px, where dist(a, b) = |a - b|;
//     Notional  the order's value px * qty, in tick-shares (ticks times shares), is above
//               max_notional.
//   size_ok, band_ok and notional_ok are the three checks passing; the spec computes over int, so
//   it never overflows. px, qty and ref_px are at most 0xFFFF_FFFF, ref_px > 0, and
//   band_bps <= 10_000 (a band of at most 100%): every product the code needs fits in u64.
//
// GUIDE
//   Entries R1–R3 and a worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · gate
  1. Size first: return Err(Reject::Size) when qty is 0 or above max_qty. The code after this
     early return knows the size check passed, as the later ensures clauses assume.           R1
  2. The distance d = |px - ref_px| as a u64, with a branch so that neither subtraction can
     underflow.                                                                                R2
  3. The band test, strict > as in band_ok: d * 10_000 against band_bps * ref_px. d * 10_000
     is a variable times a literal and fits by itself. band_bps * ref_px is a product of two
     variables: before the `if`, prove it fits in u64 with a nonlinear_arith assert whose
     requires are the bounds on those two variables.                                           R3
  4. The notional test, strict > as in notional_ok: px * qty against max_notional, after a fit
     of its own.                                                                            R3 W1
  5. Every check passed: Ok(()).                                                               R1
  Checkpoints. Without the band fit: "possible arithmetic underflow/overflow" on
  band_bps * ref_px, ✘ band_bps * ref_px < 18446744073709551616. Without the notional fit: the
  same error on px * qty, ✘ px * qty < 18446744073709551616. With d = px - ref_px (no branch):
  the same error, ✘ 0 <= px - ref_px. With the Size check moved below the notional test:
  "postcondition not satisfied" on the first ensures, ✘ r == Err(Size).
*/
// BEGIN SPEC
enum Reject {
    Size,
    Band,
    Notional,
}

spec fn dist(a: int, b: int) -> int {
    if a >= b { a - b } else { b - a }
}

spec fn size_ok(qty: u64, max_qty: u64) -> bool {
    0 < qty <= max_qty
}

spec fn band_ok(px: u64, ref_px: u64, band_bps: u64) -> bool {
    dist(px as int, ref_px as int) * 10_000 <= band_bps * ref_px
}

spec fn notional_ok(px: u64, qty: u64, max_notional: u64) -> bool {
    px * qty <= max_notional
}

fn gate(px: u64, qty: u64, ref_px: u64, band_bps: u64, max_qty: u64, max_notional: u64) -> (r: Result<(), Reject>)
    requires
        px <= 0xFFFF_FFFF,
        qty <= 0xFFFF_FFFF,
        0 < ref_px <= 0xFFFF_FFFF,
        band_bps <= 10_000,
    ensures
        !size_ok(qty, max_qty) ==> r == Err(Reject::Size),
        size_ok(qty, max_qty) && !band_ok(px, ref_px, band_bps) ==> r == Err(Reject::Band),
        size_ok(qty, max_qty) && band_ok(px, ref_px, band_bps) && !notional_ok(px, qty, max_notional)
            ==> r == Err(Reject::Notional),
        size_ok(qty, max_qty) && band_ok(px, ref_px, band_bps) && notional_ok(px, qty, max_notional)
            ==> r == Ok(()),
// END SPEC
{
    if qty == 0 || qty > max_qty {
        return Err(Reject::Size);
    }
    // WHY: px - ref_px underflows u64 when px < ref_px; each branch subtracts the smaller one.
    let d: u64 = if px >= ref_px { px - ref_px } else { ref_px - px };
    // WHY: a product of two variables is nonlinear; without this bound the `*` may overflow.
    assert(band_bps * ref_px <= 10_000 * 0xFFFF_FFFF) by (nonlinear_arith)
        requires band_bps <= 10_000, ref_px <= 0xFFFF_FFFF;
    if d * 10_000 > band_bps * ref_px {
        return Err(Reject::Band);
    }
    assert(px * qty <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith)
        requires px <= 0xFFFF_FFFF, qty <= 0xFFFF_FFFF;
    if px * qty > max_notional {
        return Err(Reject::Notional);
    }
    Ok(())
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three checks in the frozen order, each an early return Err (R1). The band needs |px - ref_px|
    with no underflow (R2), and the two products of two variables need a fit first (R3). W1 does
    a first check and one fit; the band is the step W1 does not show.
H2. Size: qty == 0 || qty > max_qty. Distance: if px >= ref_px { px - ref_px } else { ref_px - px }.
    Band: d * 10_000 > band_bps * ref_px. Notional: px * qty > max_notional. Both strict, as the
    spec. Before each `if` with a product of two variables, a nonlinear_arith assert bounding it.
H3. assert(band_bps * ref_px <= 10_000 * 0xFFFF_FFFF) by (nonlinear_arith)
        requires band_bps <= 10_000, ref_px <= 0xFFFF_FFFF;
    assert(px * qty <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith)
        requires px <= 0xFFFF_FFFF, qty <= 0xFFFF_FFFF;
    each just before the `if` that computes that product.
*/
