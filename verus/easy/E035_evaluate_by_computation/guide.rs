/* Guide for E035 (Evaluate by computation).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). A failing `by (compute)` probe stops Verus with
    one error and no `verification results` line: that is its answer.
  - When a postcondition or assertion fails, the note under the error (--expand-errors) repeats
    the clause.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E035_evaluate_by_computation/guide.rs` verifies
    the file as it stands; `tools/guide_sync.py -v verus E035` runs every experiment and prints
    what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (no pow2, no tri).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert), and E009
(a recursive spec fn unfolds only one level per call that appears in a goal: its fuel is 1).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// fact(n) = 1 * 2 * ... * n, the factorials 1, 1, 2, 6, 24, 120, ... (fact(0) == 1).
pub open spec fn fact(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { n * fact((n - 1) as nat) }
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (compute);` changes the GOAL: Verus first runs its interpreter on F, unfolding
// every call of a spec fn and doing the arithmetic, and the solver gets what is left (here:
// `true`). Afterwards F is known. A plain `assert(F);` gets one unfolding per call (E009), so
// fact(20) would take a chain of 20 asserts. A wrong value is caught by the interpreter: Verus
// stops with "expression simplifies to `a == b`, which evaluates to false".
proof fn r1_compute()
    ensures
        fact(20) == 2432902008176640000,
{
    // ? assert(fact(20) == 2432902008176640000);
    // ? assert(fact(20) == 2432902008176640001) by (compute);
    assert(fact(20) == 2432902008176640000) by (compute);  // ◀ R1
}

// R2 · `assert(F) by (compute);` on a CLOSED term F (no variables, only spec fns, literals and
// arithmetic) changes the GOAL F to `true`, and F is known afterwards. The interpreter does not
// use the context, so `n == 12` from the requires does not help it, and fact(n) never reaches its
// base case: Verus stops with "assert_by_compute exceeded maximum recursion depth". Evaluate the
// closed term fact(12); the solver then puts that known fact together with n == 12 to prove the
// ensures.
proof fn r2_closed(n: nat)
    requires
        n == 12,
    ensures
        fact(n) == 479001600,
{
    // ? assert(fact(n) == 479001600) by (compute);
    assert(fact(12) == 479001600) by (compute);  // ◀ R2
}

} // verus!
