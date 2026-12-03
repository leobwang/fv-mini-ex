/* Guide for E009 (Unfold pow2 by hand).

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
  - From a terminal: `tools/check-file verus/easy/E009_unfold_pow2_by_hand/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E009` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no pow2).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// tri(n) = 0 + 1 + ... + n, the triangular numbers 0, 1, 3, 6, 10, ... with ONE recursive call:
// tri(n) is defined from tri(n - 1).
pub open spec fn tri(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { n + tri((n - 1) as nat) }
}

// lucas(n): the Lucas numbers 2, 1, 3, 4, 7, 11, ... with TWO recursive calls: each value is the
// sum of the previous two.
pub open spec fn lucas(n: nat) -> nat
    decreases n,
{
    if n == 0 { 2 } else if n == 1 { 1 } else { lucas((n - 1) as nat) + lucas((n - 2) as nat) }
}

// ==== Part R ==================================================================================

// R1 · `assert(F);` changes the GOAL, then the CONTEXT: F must be proved at this line, and from
// then on F is known. With a recursive spec fn it is also how a call gets unfolded: every call
// f(c) that appears in the function's code (an assert, a let, the ensures) is unfolded ONE level
// ("fuel 1"), and the calls that unfolding produces stay closed. The ensures mentions tri(1), which
// unfolds to 1 + tri(0), but that tri(0) is not unfolded, so tri(1) == 1 is out of reach until
// tri(0) itself appears in the code. (A trivially true assert(tri(0) == tri(0)); does not count:
// Verus simplifies it away.)
proof fn r1_one_level()
    ensures
        tri(1) == 1,
{
    // ? assert(tri(2) == 2 + tri(1));
    // ? assert(tri(2) == 3);
    assert(tri(0) == 0);  // ◀ R1
}

// R2 · a chain of asserts, from the base up, changes the CONTEXT one level at a time: each assert
// unfolds the call it mentions (R1), needs the value stated on the line above it, and adds the
// next value.
// Remove a link and the assert after it fails: its unfolding meets a call whose value is unknown.
proof fn r2_chain()
    ensures
        tri(3) == 6,
{
    // ? assert(tri(3) == 6);
    assert(tri(0) == 0);  // ◀ R2
    assert(tri(1) == 1);  // ◀ R2
    assert(tri(2) == 3);  // ◀ R2
}

// ==== Part W ==================================================================================

// W1 · R2 with TWO recursive calls: lucas(k) unfolds to lucas(k - 1) + lucas(k - 2), so each
// assert in the chain needs the values of the TWO lines above it, and the chain starts with two
// base values.
proof fn w1_two_calls()
    ensures
        lucas(4) == 7,
{
    assert(lucas(0) == 2);  // ◀ W1
    assert(lucas(1) == 1);  // ◀ W1
    assert(lucas(2) == 3);  // ◀ W1
    assert(lucas(3) == 4);  // ◀ W1
}

// W2 · R1 on a symbolic argument: there is no base value to start from, and none is needed. The
// ensures mentions tri(n + 2) and tri(n); one assert that mentions tri(n + 1) unfolds the level in
// between, and the rest is arithmetic.
proof fn w2_symbolic(n: nat)
    ensures
        tri(n + 2) == tri(n) + 2 * n + 3,
{
    assert(tri(n + 1) == n + 1 + tri(n));  // ◀ W2
}

} // verus!
