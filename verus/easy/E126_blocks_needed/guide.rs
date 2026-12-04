/* Guide for E126 (KV blocks for a sequence).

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
  - From a terminal: `tools/check-file verus/easy/E126_blocks_needed/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E126` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (u32 instead of u64, groups of 8
instead of blocks of 16, rounding up to a multiple of 8 instead of counting groups).
Assumed: Verus basics (fn, requires/ensures, let, if, u32/u64, spec fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// round8(x) = x rounded up to a multiple of 8: 0 stays 0, 1..8 become 8, 9..16 become 16.
pub open spec fn round8(x: int) -> int {
    8 * ((x + 7) / 8)
}

// ==== Part R ==================================================================================

// R1 · exec `+` adds an OVERFLOW goal to the GOAL LIST: `x + 7` on u32 must stay below 2^32,
// which fails for the 7 largest u32 values. A test before the addition removes the goal: in the
// code after `if x > 0xFFFF_FFF8 { return …; }` the verifier knows x <= 0xFFFF_FFF8. The goal is
// on the exec `+` itself, so dividing afterwards does not help: `(x + 7) / 8` overflows too.
fn r1_add_capped(x: u32) -> (r: u32)
    ensures
        r == if x <= 0xFFFF_FFF8 { x + 7 } else { 0xFFFF_FFFF },
{
    // ? let bad: u32 = (x + 7) / 8;
    if x > 0xFFFF_FFF8 {
        return 0xFFFF_FFFF;  // ◀ R1
    }
    x + 7
}

// R2 · exec `/` and `%` by a LITERAL change the CONTEXT: for x / 8 and x % 8 the verifier knows
// x == 8 * (x / 8) + x % 8 and 0 <= x % 8 < 8, so x / 8 is at most u32::MAX / 8 and `x / 8 + 1`
// cannot overflow. Neither adds an overflow goal (only "divisor != 0", true for 8). By a
// VARIABLE d it knows only the bounds 0 <= x % d < d and x / d <= x, not the equation.
fn r2_literal(x: u32) -> (r: u32)
    ensures
        r == x / 8 + 1,
{
    // ? assert(x == 8 * (x / 8) + x % 8);
    // ? assert(x % 8 < 8);
    // ? assert(x / 8 <= 0x1FFF_FFFF);
    x / 8 + 1
}

fn r2_variable(x: u32, d: u32) -> (r: u32)
    requires
        d > 0,
    ensures
        r == x % d,
{
    // ? assert(x % d < d);
    // ? assert(x == d * (x / d) + x % d);
    x % d
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: round x up to a multiple of 8. Start from x rounded down, x - x % 8 (that is
// 8 * (x / 8), by R2), and add 8 when there is a remainder. Here the RESULT itself can pass
// u32::MAX (for x > 0xFFFF_FFF8), so the bound is a `requires`; the subtraction and the test
// need nothing.
fn w1_round_up(x: u32) -> (r: u32)
    requires
        x <= 0xFFFF_FFF8,  // ◀ W1
    ensures
        r == round8(x as int),
{
    let mut r = x - x % 8;
    // ? assert(r == 8 * (x / 8));
    if x % 8 != 0 {
        r = r + 8;  // ◀ W1
    }
    r
}

} // verus!
