/* Guide for E004 (Average without overflow).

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
  - From a terminal: `tools/check-file verus/easy/E004_average/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E004` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (no averages).
Assumed: Verus basics (fn, requires/ensures, u64, spec fn, proof fn, assert).
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · exec arithmetic adds an OVERFLOW goal to the GOAL LIST: `x + 3` on u64 must stay below
// 2^64. Spec code (requires, ensures, assert) computes on int, where `x as int + 3` never
// overflows and adds no goal. Here a `requires` bound discharges the overflow goal; a function
// whose `requires` is fixed (or empty) must instead never form a value above u64::MAX in u64.
fn r1_add_three(x: u64) -> (r: u64)
    requires
        x <= u64::MAX - 3,  // ◀ R1
    ensures
        r == x as int + 3,
{
    // ? assert(x as int + 3 <= u64::MAX);
    // ? assert(x + x == 2 * x);
    // ? let bad: u64 = x + x;
    x + 3
}

// R2 · `/` and `%` change the GOAL. By a LITERAL they are linear arithmetic, which the verifier
// does by itself: x == 2 * (x / 2) + x % 2 and x % 2 < 2 are known with no step, so an
// expression built from `/ 2` and `% 2` is proved equal to another by the verifier alone. On u64
// they never overflow. By a VARIABLE d the product d * (x / d) is nonlinear: the verifier does
// not connect x / d with x % d until a step supplies it (`by (nonlinear_arith)`).
proof fn r2_div_mod(x: nat, d: nat)
    requires
        d > 0,
    ensures
        x == d * (x / d) + x % d,
{
    // ? assert(x == 2 * (x / 2) + x % 2);
    // ? assert(x % 2 < 2);
    // ? assert(x / 2 + x / 2 <= x);
    // ? assert(x == d * (x / d) + x % d);
    assert(x == d * (x / d) + x % d) by (nonlinear_arith) requires d > 0;  // ◀ R2
}

} // verus!
