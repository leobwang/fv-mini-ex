/* Guide for E011 (Remainder by subtraction).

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
  - From a terminal: `tools/check-file verus/easy/E011_remainder_by_subtraction/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E011` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no rem, no subtraction loop).
Assumed: Verus basics (fn, requires/ensures, let mut, u32/u64, spec fn with decreases, x as nat).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// odd_part(n) = n with every factor 2 divided out (odd_part(12) == 3); odd_part(0) == 0.
pub open spec fn odd_part(n: nat) -> nat
    decreases n,
{
    if n == 0 || n % 2 == 1 { n } else { odd_part(n / 2) }
}

// ==== Part R ==================================================================================

// R1 · `while cond invariant J` changes the GOAL LIST. The verifier proves J before the first pass,
// proves that one pass of the body keeps J (assuming J and cond at the top of the body), and
// proves the code after the loop from J and !cond only. Everything else about the variables the
// loop changes is forgotten.
fn r1_while(n: u32) -> (c: u32)
    ensures
        c == n,
{
    let mut c: u32 = 0;
    while c < n
        invariant c <= n,  // ◀ R1
        decreases n - c,
    {
        // ? assert(c < n);
        c = c + 1;
    }
    // ? assert(c >= n);
    c
}

// R2 · `decreases e` on a `while` loop changes the GOAL LIST: each pass must make e smaller while
// e stays >= 0, which proves the loop ends. An exec `while` without it is rejected before any
// verification ("loop must have a decreases clause").
fn r2_decreases(n: u32) -> (k: u32)
    ensures
        k == 0,
{
    let mut k: u32 = n;
    while k > 0
        decreases k,  // ◀ R2
    {
        k = k - 1;
    }
    k
}

// R3 · loop isolation changes the CONTEXT inside a loop: the function's `requires` are NOT known
// in the body, and the `decreases` check sees only the invariant, the guard and the body. A
// precondition the loop needs (here s > 0, so that x grows) is restated in the invariant.
// (The measure is lim + s - x, not lim - x: the last pass may take x past lim, and the measure
// must still be >= 0 after every pass.)
fn r3_restate(lim: u32, s: u32) -> (x: u64)
    requires
        s > 0,
    ensures
        x >= lim,
{
    let mut x: u64 = 0;
    while x < lim as u64
        invariant s > 0,  // ◀ R3
        decreases lim + s - x,
    {
        x = x + s as u64;
    }
    x
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: compute odd_part(n) by halving x while it is even and nonzero. The invariant says
// the answer has not changed: odd_part(x) is still odd_part(n). At the end !cond says x is odd or
// 0, where odd_part(x) == x.
fn w1_odd_part(n: u64) -> (y: u64)
    ensures
        y == odd_part(n as nat),
{
    let mut x: u64 = n;
    while x != 0 && x % 2 == 0
        invariant odd_part(x as nat) == odd_part(n as nat),  // ◀ W1
        decreases x,
    {
        x = x / 2;
    }
    // ? assert(x == 0 || x % 2 == 1);
    x
}

} // verus!
