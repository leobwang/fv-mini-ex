/* Guide for E008 (Powers of two).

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
  - From a terminal: `tools/check-file verus/easy/E008_powers_of_two/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E008` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no powers of two).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, assert, nat and int).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// The entries define their own spec fns: r1_tri (R1) and w1_half (W1). Defining a recursive
// spec fn is the construct this exercise teaches.

// ==== Part R ==================================================================================

// R1 · `decreases n,` on a recursive spec fn changes the GOAL LIST: Verus accepts a recursive
// definition only with a termination measure, and then adds one goal per recursive call: the
// argument's measure is smaller than n (for a nat it is >= 0 by itself). The clause goes between
// the signature and the body. r1_tri(n) = 0 + 1 + ... + n.
pub open spec fn r1_tri(n: nat) -> nat
    decreases n,  // ◀ R1
{
    if n == 0 { 0 } else { n + r1_tri((n - 1) as nat) }
}

// ? spec fn r1_loop(n: nat) -> nat decreases n, { if n == 0 { 0 } else { 1 + r1_loop(n) } }

// What a definition gives a proof: each use of r1_tri unfolds ONE level by itself, so a fact one
// level deep needs no proof at all, while a concrete value several levels deep is not known.
proof fn r1_one_level(n: nat) {
    // ? assert(r1_tri(0) == 0);
    // ? assert(r1_tri(n + 1) == n + 1 + r1_tri(n));
    // ? assert(r1_tri(3) == 6);
}

// R2 · `(n - 1) as nat`, exact where n > 0 is known. On nat, `n - 1` is an int (it may be -1), so
// it cannot be passed where a nat is expected (the first probe shows that type error). `as nat`
// converts back, and the result is n - 1 only where n > 0 is known; for a negative value the cast
// is unspecified. The step you toggle is that fact n > 0, which the cast depends on: it changes
// the CONTEXT, and without it `(n - 1) as nat < n` is not provable. In a recursive spec fn, the
// `else` branch of `if n == 0` supplies n > 0 to the call's termination goal the same way.
proof fn r2_cast(n: nat)
    requires
        n > 0,  // ◀ R2
    ensures
        ((n - 1) as nat) < n,
{
    // ? let m: nat = n - 1;
    // ? assert(((n - 1) as nat) == n - 1);
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: w1_half(n) = n / 2, by stepping down 2 at a time. The call is at (n - 2) as nat,
// so the base case must cover every n where n - 2 would be negative: n < 2, not just n == 0.
pub open spec fn w1_half(n: nat) -> nat
    decreases n,  // ◀ W1
{
    if n < 2 { 0 } else { 1 + w1_half((n - 2) as nat) }
}

// ? spec fn w1_bad(n: nat) -> nat decreases n, { if n == 0 { 0 } else { 1 + w1_bad((n - 2) as nat) } }

} // verus!
