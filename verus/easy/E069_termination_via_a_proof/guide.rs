/* Guide for E069 (Termination via a proof).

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
  - From a terminal: `tools/check-file verus/easy/E069_termination_via_a_proof/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E069` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no num_digits).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert), calling a
lemma (its ensures become known at the call), and `assert(F) by (nonlinear_arith) requires ..;`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// digit_sum(n, b): the sum of the digits of n written in base b (b >= 2; 0 when b < 2). Each call
// adds the last digit n % b and recurses on the other digits, n / b. With a plain `decreases n`,
// Verus reports "could not prove termination": it does not see n / b < n by itself. So the
// termination proof is a separate proof fn, named after `via` (R1).
pub open spec fn digit_sum(n: nat, b: nat) -> nat
    decreases n via r1_digit_sum_decreases
{
    if b < 2 || n == 0 { 0 } else { n % b + digit_sum(n / b, b) }
}

// shrink(n, k): taking k/(k+1) of a positive n (rounded down) makes it smaller.
proof fn shrink(n: nat, k: nat)
    requires
        n > 0,
    ensures
        n * k / (k + 1) < n,
{
    assert(n * k < n * (k + 1)) by (nonlinear_arith) requires n > 0;
    assert(n * k / (k + 1) < n) by (nonlinear_arith) requires n * k < n * (k + 1);
}

// steps_down(n, k): how many times n can be replaced by n * k / (k + 1) before it reaches 0.
// Its termination proof is W1's via fn.
pub open spec fn steps_down(n: nat, k: nat) -> nat
    decreases n via w1_steps_down_decreases
{
    if k == 0 || n == 0 { 0 } else { 1 + steps_down(n * k / (k + 1), k) }
}

// ==== Part R ==================================================================================

// R1 · `decreases e via f` with `#[via_fn] proof fn f` changes the GOAL LIST: the termination goal
// of each recursive call (the measure e at the call's arguments is smaller than e) moves to the
// end of f's body. There it is proved with every fact f's body established, under the condition
// of the branch that makes the call. f takes the spec fn's parameters and has no requires or
// ensures, so its body starts knowing nothing about them: restate the branch with an `if`.
#[via_fn]
proof fn r1_digit_sum_decreases(n: nat, b: nat) {
    // ? assert(b >= 2);
    // ? assert(n / b < n) by (nonlinear_arith) requires b >= 2, n > 0;
    if b >= 2 && n > 0 {
        // ? assert(n / b < n);
        assert(n / b < n) by (nonlinear_arith) requires b >= 2, n > 0;  // ◀ R1
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + a lemma call: the via fn's body is an ordinary proof body, so a lemma proved elsewhere
// can supply the fact. shrink(n, k) ensures n * k / (k + 1) < n, the termination goal of
// steps_down's call.
#[via_fn]
proof fn w1_steps_down_decreases(n: nat, k: nat) {
    if k > 0 && n > 0 {
        shrink(n, k);  // ◀ W1
    }
}

} // verus!
