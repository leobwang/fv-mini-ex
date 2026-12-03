/* Guide for E070 (Memoized evaluation).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F) by (...);` asks
    "can this evaluate F?" (it verifies: yes; it fails: no). A failing `by (compute_only)` probe
    stops Verus with one error and no `verification results` line: that is its answer.
  - When a postcondition fails, the note under the error (--expand-errors) repeats the clause.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E070_memoized_evaluation/guide.rs` verifies the
    file as it stands; `tools/guide_sync.py -v verus E070` runs every experiment and prints what
    it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no fib).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert), and E035
(`assert(F) by (compute);` evaluates a closed term with Verus's interpreter).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// lucas(n): the Lucas numbers 2, 1, 3, 4, 7, 11, 18, ... Each value is the sum of the previous
// two, so evaluating lucas(n) naively makes two recursive calls per level: about 1.6^n calls.
pub open spec fn lucas(n: nat) -> nat
    decreases n,
{
    if n == 0 { 2 } else if n == 1 { 1 } else { lucas((n - 1) as nat) + lucas((n - 2) as nat) }
}

// lucas_memo: the same definition, marked #[verifier::memoize] (R1). The attribute changes no
// fact about the function; it only makes Verus's interpreter remember the value of each call.
#[verifier::memoize]
pub open spec fn lucas_memo(n: nat) -> nat
    decreases n,
{
    if n == 0 { 2 } else if n == 1 { 1 } else { lucas_memo((n - 1) as nat) + lucas_memo((n - 2) as nat) }
}

// ==== Part R ==================================================================================

// R1 · `#[verifier::memoize]` on a spec fn changes how a GOAL is evaluated by `by (compute_only)`:
// the interpreter stores the value of each call lucas_memo(k) the first time it computes it and
// reuses it afterwards, so lucas_memo(60) costs 61 evaluations instead of about 10^12. Without the
// attribute, a small value still evaluates (lucas(15)), but lucas(60) never finishes: Verus stops
// with "assert_by_compute timed out". The SMT solver alone (step off) unfolds one level only.
proof fn r1_memoize()
    ensures
        lucas_memo(60) == 3461452808002,
{
    // ? assert(lucas(15) == 1364) by (compute_only);
    // ? assert(lucas(60) == 3461452808002) by (compute_only);
    assert(lucas_memo(60) == 3461452808002) by (compute_only);  // ◀ R1
}

// R2 · `by (compute_only)` vs `by (compute)`: both change the GOAL by running the interpreter on
// it first. `by (compute_only)` must reduce the whole assertion to `true`, or Verus stops with
// "failed to simplify down to true". `by (compute)` hands what is left (here 228826127 + x > x)
// to the SMT solver, which can use x. With no variables left, both work.
proof fn r2_compute(x: int)
    ensures
        lucas_memo(40) + x > x,
{
    // ? assert(lucas_memo(40) + x > x) by (compute_only);
    assert(lucas_memo(40) + x > x) by (compute);  // ◀ R2
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 on a variable whose value is known: the interpreter works on closed terms only, so
// it cannot use `n == 50` from the requires. Evaluate the closed term lucas_memo(50); the SMT
// solver then replaces n by 50 in the ensures by itself.
proof fn w1_known_value(n: nat)
    requires
        n == 50,
    ensures
        lucas_memo(n) > 1000000000,
{
    // ? assert(lucas_memo(n) > 1000000000) by (compute_only);
    assert(lucas_memo(50) == 28143753123) by (compute_only);  // ◀ W1
}

} // verus!
