/* Guide for E037 (Floor division of signed ints).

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
  - From a terminal: `tools/check-file verus/easy/E037_floor_division_of_signed_ints/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus E037` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (division by 10).
Part W: entries combined, on an object that is not the exercise's (a remainder, not a quotient).
Assumed: Verus basics (fn, requires/ensures, i64, int, assert, if/else and return in exec code).
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · exec `/` versus spec `/`. The step is a `requires`: it changes the CONTEXT. In exec code
// `x / 10` on i64 is Rust's division: it rounds toward zero, so -17 / 10 is -1. In spec code
// (requires, ensures, assert) `x / 10` is on int and rounds down (toward -infinity), so -17 / 10
// is -2. The goal `r == x / 10` (spec) about an exec `x / 10` therefore holds only where the two
// agree; the step adds the context fact x >= 0, which restricts x to exactly those values.
// (`-17int` is the literal -17 of type int; `-17i64` is -17 of type i64.)
fn r1_tenths(x: i64) -> (r: i64)
    requires
        x >= 0,  // ◀ R1
    ensures
        r == x / 10,
{
    // ? assert((-17int) / 10 == -2);
    // ? let q: i64 = -17i64 / 10; assert(q == -1);
    // ? assert(-17i64 / 10 == -1);
    x / 10
}

// R2 · exec `%` versus spec `%`. The step is a `requires`: it changes the CONTEXT. In exec code
// `x % 10` on i64 takes the sign of x: -17 % 10 is -7, anywhere in -9..=9. In spec code `x % 10`
// on int is always in 0..=9: -17 % 10 is 3. Both are 0 for the same x, and for such x (an exact
// division) exec and spec `/` agree too, whatever the sign of x: the step adds the context fact
// x % 10 == 0, another set of x where the two divisions agree.
fn r2_exact_tenths(x: i64) -> (r: i64)
    requires
        x % 10 == 0,  // ◀ R2
    ensures
        r == x / 10,
{
    // ? assert((-17int) % 10 == 3);
    // ? let m: i64 = -17i64 % 10; assert(m == -7);
    // ? assert(-17i64 % 10 == -7);
    x / 10
}

// ==== Part W ==================================================================================

// W1 · R2 and a branch on the sign: the remainder of x by 10 the spec's way (always 0..=9), from
// the exec remainder. Where the exec remainder is negative it is exactly 10 below the spec's.
fn w1_spec_rem(x: i64) -> (d: i64)
    ensures
        d == x % 10,
        0 <= d < 10,
{
    let m = x % 10;
    // ? assert(m >= 0);
    if m < 0 {
        return m + 10;  // ◀ W1
    }
    m
}

} // verus!
