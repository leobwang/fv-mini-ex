/* Guide for E016 (Square of a u32).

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
  - From a terminal: `tools/check-file verus/easy/E016_square_of_a_u32/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E016` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no square of a u32).
Assumed: Verus basics (exec fn, requires/ensures, u16/u32/u64, assert).
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · the widening cast `a as u64` changes the GOAL. Exec arithmetic adds an overflow goal: the
// result must fit the type the operation is computed in. `a + a` on a u32 is computed in u32 and
// may overflow; after `let a = a as u64;` (same value, now a u64) it is computed in u64, where
// it fits. Casting the result instead, `(a + a) as u64`, is too late: the u32 addition and its
// overflow goal come first. (The final `as u64` is a no-op once a is a u64; it is there so the
// line still compiles with the step commented out.)
fn r1_double(a: u32) -> (r: u64)
    ensures
        r == 2 * a,
{
    let a = a as u64;  // ◀ R1
    // ? assert(a + a <= 2 * u32::MAX);
    (a + a) as u64
}

// R2 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL: F is proved by a separate
// prover that reasons about products of variables, which the default solver does not do (it
// cannot multiply the bounds w <= 10^6 and h <= 10^6). That prover sees ONLY its own `requires`
// A (and the types of the variables in F): the function's `requires` are not visible to it, so
// restate them. Afterwards F is known, and it covers the overflow goal of the exec `w * h`.
fn r2_area(w: u64, h: u64) -> (r: u64)
    requires
        w <= 1_000_000,
        h <= 1_000_000,
    ensures
        r == w * h,
{
    // ? assert(w * h <= 1_000_000_000_000);
    // ? assert(w * h <= 1_000_000_000_000) by (nonlinear_arith);
    assert(w * h <= 1_000_000_000_000) by (nonlinear_arith) requires w <= 1_000_000, h <= 1_000_000;  // ◀ R2
    w * h
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 with three factors: the volume a * b * c of a box with u16 sides, in u64. Widen
// first (R1). `x * y * z` is `(x * y) * z`: two exec multiplications, so two overflow goals, and
// one bound for each (R2): a bound on the whole product says nothing about the inner `x * y` to
// the default solver. Stated on the u16 variables a, b themselves, a bound needs no `requires`:
// their types already say a, b <= 0xFFFF.
fn w1_volume(a: u16, b: u16, c: u16) -> (v: u64)
    ensures
        v == a * b * c,
{
    let (x, y, z) = (a as u64, b as u64, c as u64);
    // ? assert(a * b <= 0xFFFF * 0xFFFF) by (nonlinear_arith);
    assert(x * y <= 0xFFFF * 0xFFFF) by (nonlinear_arith) requires x <= 0xFFFF, y <= 0xFFFF;  // ◀ W1
    assert(x * y * z <= 0xFFFF * 0xFFFF * 0xFFFF) by (nonlinear_arith) requires x <= 0xFFFF, y <= 0xFFFF, z <= 0xFFFF;  // ◀ W1
    x * y * z
}

} // verus!
