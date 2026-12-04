/* Guide for M246 (Microprice lies between bid and ask).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/20_trading_systems/M246_microprice_between_quotes/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M246` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no prices, no quote sizes).
Assumed: Verus basics (fn, requires/ensures, u64, spec arithmetic on int, proof fn, proof
blocks, casts with `as`).
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_div_is_ordered, lemma_div_multiples_vanish};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Rectangles w x h (areas in square pixels) and a progress bar: `width` pixels wide, `done` of
// `total` work units finished. Every size is at most 0xFFFF_FFFF (2^32 - 1).

// ==== Part R ==================================================================================

// R1 · the product of two variables adds an OVERFLOW goal to the GOAL LIST that the verifier does
// not prove from bounds on the factors: it does not multiply bounds. `assert(x * y <= K * K) by
// (nonlinear_arith) requires x <= K, y <= K;` proves the product's bound (from its own requires
// only) and afterwards the bound is known. Two products of 32-bit values can add up past 2^64,
// so their sum is computed in u128: widen each factor (`w0 as u128`), then multiply.
fn r1_two_areas(w0: u64, h0: u64, w1: u64, h1: u64) -> (a: u128)
    requires
        w0 <= 0xFFFF_FFFF,
        h0 <= 0xFFFF_FFFF,
        w1 <= 0xFFFF_FFFF,
        h1 <= 0xFFFF_FFFF,
    ensures
        a == w0 * h0 + w1 * h1,
{
    assert(w0 * h0 <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith) requires w0 <= 0xFFFF_FFFF, h0 <= 0xFFFF_FFFF;  // ◀ R1
    assert(w1 * h1 <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith) requires w1 <= 0xFFFF_FFFF, h1 <= 0xFFFF_FFFF;  // ◀ R1
    // ? let bad: u64 = w0 * h0 + w1 * h1;
    (w0 as u128) * (h0 as u128) + (w1 as u128) * (h1 as u128)
}

// R2 · `assert(F) by (nonlinear_arith) requires A;` for an INEQUALITY between products changes the
// GOAL, then the CONTEXT. Without it the verifier does not know that multiplying both sides of
// a <= b by x >= 0 keeps the order, nor that x * (a + b) == x * a + x * b. Inside the block only
// A is visible (plus the type ranges of machine-typed variables): a name for a product, such as
// t == x * b, must be stated in A again.
proof fn r2_scale(x: int, a: int, b: int, t: int)
    requires
        0 <= x,
        a <= b,
        t == x * b,
    ensures
        x * a <= t,
{
    // ? assert(x * a <= x * b);
    // ? assert(x * (a + b) == x * a + x * b);
    // ? assert(x * a <= t) by (nonlinear_arith) requires 0 <= x, a <= b;
    assert(x * a <= t) by (nonlinear_arith) requires 0 <= x, a <= b, t == x * b;  // ◀ R2
}

// R3 · `lemma_div_is_ordered(x, y, d);` changes the CONTEXT: from x <= y and 0 < d (its requires,
// goals at the call) it gives x / d <= y / d. Division by a variable is monotone, but the
// verifier does not know that by itself.
proof fn r3_ordered(x: int, y: int, d: int)
    requires
        x <= y,
        0 < d,
    ensures
        x / d <= y / d,
{
    // ? assert(x / d <= y / d) by (nonlinear_arith) requires x <= y, 0 < d;
    lemma_div_is_ordered(x, y, d);  // ◀ R3
}

// R4 · `lemma_div_multiples_vanish(x, d);` changes the CONTEXT: for 0 < d it gives
// (d * x) / d == x. Also not known by itself, for a variable d. The fact is about the term
// (d * x) / d, with d first: the same quotient written (x * d) / d is not always matched to it
// (the probe below fails), so write the product the lemma's way.
proof fn r4_vanish(x: int, d: int)
    requires
        0 < d,
    ensures
        (d * x) / d == x,
{
    lemma_div_multiples_vanish(x, d);  // ◀ R4
    // ? assert((x * d) / d == x);
}

// R5 · a narrowing cast `q as u64` (q: u128) changes the CONTEXT only when q is known to fit:
// then `q as u64 == q`. When it is not known to fit, the verifier does not know the cast's value
// (at run time it is q % 2^64, but that is not known to Verus), and nothing about it can be
// proved. There is no error at the cast itself.
fn r5_narrow(q: u128, cap: u64) -> (r: u64)
    requires q <= cap,  // ◀ R5
    ensures
        r == q,
{
    // ? assert((q + cap) as u64 == q + cap);
    q as u64
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: how many pixels of the bar to fill, width * done / total rounded down,
// never more than the whole bar. The product fits (R1); width * done <= total * width (R2, with
// total first, as R4's lemma states it); divide both sides by total (R3); and
// (total * width) / total is width (R4).
fn w1_fill(width: u64, done: u64, total: u64) -> (px: u64)
    requires
        width <= 0xFFFF_FFFF,
        total <= 0xFFFF_FFFF,
        done <= total,
        total > 0,
    ensures
        px == (width * done) / (total as int),
        px <= width,
{
    assert(width * done <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith) requires width <= 0xFFFF_FFFF, done <= 0xFFFF_FFFF;  // ◀ W1
    let px = width * done / total;
    proof {
        assert(width * done <= total * width) by (nonlinear_arith) requires done <= total;  // ◀ W1
        lemma_div_is_ordered(width * done, total * width, total as int);  // ◀ W1
        lemma_div_multiples_vanish(width as int, total as int);  // ◀ W1
    }
    px
}

} // verus!
