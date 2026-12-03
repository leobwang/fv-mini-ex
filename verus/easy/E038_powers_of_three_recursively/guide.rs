/* Guide for E038 (Powers of three, recursively).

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
  - From a terminal: `tools/check-file verus/easy/E038_powers_of_three_recursively/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E038` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no powers of three).
Assumed: Verus basics (exec fn with requires/ensures, u64, spec fn with decreases, assert,
nat and `as nat`).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// halvings(n) = how many times n can be halved (rounding down) before it drops below 2: the
// position of n's highest set bit.
pub open spec fn halvings(n: nat) -> nat
    decreases n,
{
    if n < 2 { 0 } else { 1 + halvings(n / 2) }
}

// odd_digits(n) = every decimal digit of n is odd. It peels off the last digit, n % 10, and
// recurses on the others, n / 10.
pub open spec fn odd_digits(n: nat) -> bool
    decreases n,
{
    if n < 10 { n % 2 == 1 } else { n % 10 % 2 == 1 && odd_digits(n / 10) }
}

// ==== Part R ==================================================================================

// R1 · `decreases n,` on a recursive exec fn changes the GOAL LIST, exactly as on a spec fn:
// Verus accepts a fn that calls itself only with a termination measure, and every recursive call
// adds a goal: the measure at the call's argument is smaller than n (a u64 is >= 0 by itself).
// The clause goes after the ensures, before the body. Here the call sits in the branch that knows
// n > 0, which is what makes n / 2 < n provable.
fn r1_halve_down(n: u64)
    decreases n,  // ◀ R1
{
    if n > 0 {
        r1_halve_down(n / 2);
    }
    // ? r1_halve_down(n / 2);
}

// R2 · a recursive call changes the CONTEXT like any call: after `let h = f(m);` the verifier
// knows f's ensures at m, and nothing else about h. For the call to itself this is the induction
// hypothesis: the ensures, assumed for the smaller argument. So the ensures must carry every fact
// a caller needs, the recursive caller included. Here `1 + h` is an exec addition: it needs a
// bound on h, and the only place h's bound can come from is the ensures clause r <= n.
fn r2_halvings(n: u64) -> (r: u64)
    ensures
        r == halvings(n as nat),
        r <= n,  // ◀ R2
    decreases n,
{
    if n < 2 {
        0
    } else {
        let h = r2_halvings(n / 2);
        // ? assert(h == halvings((n / 2) as nat));
        // ? assert(h <= n / 2);
        // ? assert(halvings(n as nat) == 1 + halvings((n / 2) as nat));
        // ? assert(h == halvings((n - 1) as nat));
        1 + h
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: decide odd_digits(n) with an exec fn whose branches are the spec fn's branches,
// in the same order. In the last branch the recursive call's ensures (R2) is odd_digits at n / 10,
// which is exactly what odd_digits(n) unfolds to; `&&` combines it with the digit test.
fn w1_odd_digits(n: u64) -> (r: bool)
    ensures
        r == odd_digits(n as nat),
    decreases n,  // ◀ W1
{
    if n < 10 {
        n % 2 == 1
    } else {
        n % 10 % 2 == 1 && w1_odd_digits(n / 10)
    }
}

// ? fn w1_bad(n: u64) -> (r: bool) ensures r == odd_digits(n as nat), decreases n, { if n < 10 { n % 2 == 1 } else { w1_bad(n / 10) } }

} // verus!
