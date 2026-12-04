/* Guide for M244 (Fat-finger gate: size, price band, notional).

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
  - From a terminal: `tools/check-file verus/medium/20_trading_systems/M244_fat_finger_gate/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M244` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no orders, no prices).
Assumed: Verus basics (fn, requires/ensures, if/else, u64, spec fn, enums, Result).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Fault is the reason a check refuses its input. A function returns Ok(()) when every check
// passes and Err(the first failing check's reason) otherwise.
enum Fault {
    Zero,
    Far,
    Big,
}

// gap(u, v) = how far apart u and v are: |u - v|, over int.
spec fn gap(u: int, v: int) -> int {
    if u <= v { v - u } else { u - v }
}

// ==== Part R ==================================================================================

// R1 · `if c { return Err(Fault::V); }` (c: the condition under which a check fails; V: the
// variant of Fault it returns) changes the CONTEXT: the code after it knows !c. So the
// order of the checks is the priority: a later check runs only when every earlier one passed,
// which is what the `!earlier && later ==>` guards of the ensures say. Each clause pins one case
// to its exact result.
fn r1_first(a: u64, b: u64) -> (r: Result<(), Fault>)
    ensures
        a == 0 ==> r == Err(Fault::Zero),
        a != 0 && b > 9 ==> r == Err(Fault::Far),
        a != 0 && b <= 9 ==> r == Ok(()),
{
    // ? if b > 9 { return Err(Fault::Far); }
    if a == 0 { return Err(Fault::Zero); }  // ◀ R1
    if b > 9 { return Err(Fault::Far); }
    // ? assert(a != 0);
    Ok(())
}

// R2 · exec `x - y` on u64 adds an UNDERFLOW goal to the GOAL LIST: 0 <= x - y, which nothing
// proves for arbitrary x, y. A branch on which is larger fixes it: the code under the branch knows
// its condition (CONTEXT). Here the branch is an early return: after `if x <= y { return y - x; }`
// the code knows x > y, so the last `x - y` is safe. `if x <= y { y - x } else { x - y }` is the
// same branch as one expression. Either is the exec form of gap.
fn r2_gap(x: u64, y: u64) -> (d: u64)
    ensures
        d == gap(x as int, y as int),
{
    // ? let bad: u64 = x - y;
    if x <= y { return y - x; }  // ◀ R2
    x - y
}

// R3 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL, then the CONTEXT. An exec
// product of two variables, `x * y`, has an overflow goal x * y < 2^64 that the verifier does not
// prove from x <= 0xFFFF and y <= 0xFFFF_FFFF: multiplying two unknowns is nonlinear. The
// nonlinear_arith solver proves F from A alone, and afterwards F is known, so the product fits.
// A variable times a literal (`y * 1000`) is linear and needs nothing.
fn r3_fit(x: u64, y: u64) -> (p: u64)
    requires
        x <= 0xFFFF,
        y <= 0xFFFF_FFFF,
    ensures
        p == x * y,
{
    // ? assert(x * y <= 0xFFFF * 0xFFFF_FFFF);
    // ? assert(x * y <= 0xFFFF * 0xFFFF_FFFF) by (nonlinear_arith);
    // ? let lin: u64 = y * 1000;
    assert(x * y <= 0xFFFF * 0xFFFF_FFFF) by (nonlinear_arith) requires x <= 0xFFFF, y <= 0xFFFF_FFFF;  // ◀ R3
    x * y
}

// ==== Part W ==================================================================================

// W1 · R1 + R3: a parcel check. A side of length 0 is refused first (Zero); then an area w * h
// above max_area (Big). The area is a product of two variables, so it needs the fit before it is
// computed in exec code.
fn w1_parcel(w: u64, h: u64, max_area: u64) -> (r: Result<(), Fault>)
    requires
        w <= 0xFFFF_FFFF,
        h <= 0xFFFF_FFFF,
    ensures
        w == 0 || h == 0 ==> r == Err(Fault::Zero),
        w != 0 && h != 0 && w * h > max_area ==> r == Err(Fault::Big),
        w != 0 && h != 0 && w * h <= max_area ==> r == Ok(()),
{
    if w == 0 || h == 0 { return Err(Fault::Zero); }  // ◀ W1
    assert(w * h <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith) requires w <= 0xFFFF_FFFF, h <= 0xFFFF_FFFF;  // ◀ W1
    // ? if w * h >= max_area { return Err(Fault::Big); }
    if w * h > max_area { return Err(Fault::Big); }
    Ok(())
}

} // verus!
