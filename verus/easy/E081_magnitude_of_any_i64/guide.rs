/* Guide for E081 (Magnitude of any i64).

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
  - From a terminal: `tools/check-file verus/easy/E081_magnitude_of_any_i64/guide.rs` verifies the
    file as it stands; `tools/guide_sync.py -v verus E081` runs every experiment and prints what it
    says.
Part R: one entry per construct the exercise needs, on the guide's own objects (i32 and u32, no
magnitude).
Assumed: E001 (verus!, requires/ensures, exec vs spec code, overflow goals on exec arithmetic,
if-expressions).
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · a cast `x as u32` of a signed x changes the CONTEXT only when x is known to fit: then
// r == x is known. For a value that may lie outside u32's range (a negative x) the cast's value is
// UNKNOWN: Verus gives it no meaning (it does not assume two's-complement wrapping) and warns
// "value may be out of range of the target type". So a signed-to-unsigned cast needs x >= 0 known
// at the cast, from a `requires` or a branch condition.
fn r1_cast(x: i32) -> (r: u32)
    requires x >= 0,  // ◀ R1
    ensures r == x,
{
    // ? assert((-1i32) as u32 == 0xFFFF_FFFFu32);
    x as u32
}

// R2 · the minimum's asymmetry: i32 ranges over -2^31 ..= 2^31 - 1, one further below zero than
// above. So exec `-x` has an OVERFLOW goal that fails at i32::MIN even when x < 0 is known.
// `-(x + 1)` has none for x < 0: x + 1 lies in -2^31 + 1 ..= 0, and its negation in 0 ..= 2^31 - 1.
// In spec code the negation of the minimum is a plain int.
fn r2_neg_succ(x: i32) -> (r: i32)
    requires x < 0,  // ◀ R2
    ensures r == -x - 1,
{
    // ? let bad: i32 = -x;
    // ? assert(-(i32::MIN as int) == 0x8000_0000);
    -(x + 1)
}

// R3 · the overflow GOAL of an exec `+` belongs to the type it is computed in. After the cast,
// `u + 1` is a u32 addition, with room up to 2^32 - 1; the same `+ 1` computed in i32 before the
// cast overflows at i32::MAX. So add after widening into the type that has room.
fn r3_add_after_cast(y: i32) -> (r: u32)
    requires y >= 0,
    ensures r == y + 1,
{
    // ? let bad: u32 = (y + 1) as u32;
    y as u32 + 1
}

} // verus!
