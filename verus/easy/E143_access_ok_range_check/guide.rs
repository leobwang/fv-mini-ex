/* Guide for E143 (access_ok without wraparound).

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
  - From a terminal: `tools/check-file verus/easy/E143_access_ok_range_check/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E143` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a pipe buffer
of u32 sizes, not user addresses).
Assumed: Verus basics (fn, requires/ensures, let, if, u32/u64, bool).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// PIPE_BUF: POSIX's limit for an atomic pipe write, 4096 bytes on Linux. A write of at most
// PIPE_BUF bytes is never interleaved with other writers.
pub const PIPE_BUF: u32 = 4096;

// ==== Part R ==================================================================================

// R1 · a `const` item changes the CONTEXT: its value is known everywhere, in exec code (where it
// is a u32 like any other) and in spec code (requires, ensures, assert). A `spec const` would be
// usable only in spec code, so a bound that the code also tests is a plain `const`.
fn r1_const(n: u32) -> (r: bool)
    ensures
        r <==> n <= 4096,
{
    // ? assert(PIPE_BUF == 4096);
    n <= PIPE_BUF
}

// R2 · an exec `+` inside a test adds an OVERFLOW goal to the GOAL LIST: `used + n <= PIPE_BUF`
// computed in exec code overflows for large n, even though the answer would then be false.
// `wrapping_add` has no overflow goal, but its result is (used + n) % 2^32, so the test answers a
// different question: a huge n wraps to a small sum and passes (the C bug). Moving `used` to the
// other side, `n <= PIPE_BUF - used`, computes nothing that can overflow; the subtraction is safe
// because the `requires` puts used <= PIPE_BUF in the CONTEXT.
fn r2_room(used: u32, n: u32) -> (r: bool)
    requires
        used <= PIPE_BUF,  // ◀ R2
    ensures
        r <==> used + n <= PIPE_BUF,
{
    // ? let bad: bool = used + n <= PIPE_BUF;
    // ? return used.wrapping_add(n) <= PIPE_BUF;
    n <= PIPE_BUF - used
}

// R3 · `ensures r <==> P` on a bool result adds TWO goals to the GOAL LIST at every return:
// r ==> P (never say yes wrongly) and P ==> r (never say no wrongly). A test that is too strict
// (`<` for `<=`) or a constant `false` fails the second one: returning false needs !P.
fn r3_atomic(n: u32) -> (r: bool)
    ensures
        r <==> n as int <= PIPE_BUF as int,
{
    // ? return n < PIPE_BUF;
    // ? return false;
    n <= PIPE_BUF
}

// R4 · `A && B` in exec code changes the CONTEXT of B: B is evaluated only when A is true, so B's
// goals (an underflow, an index bound) are checked knowing A. This replaces a `requires`: with no
// precondition on used, `used <= cap && n <= cap - used` tests used first, and the subtraction
// is safe. In the other order, B is evaluated first and its goal fails.
fn r4_room_any(cap: u32, used: u32, n: u32) -> (r: bool)
    ensures
        r <==> used as int + n as int <= cap as int,
{
    // ? let bad: bool = n <= cap - used && used <= cap;
    used <= cap &&  // ◀ R4
    n <= cap - used
}

} // verus!
