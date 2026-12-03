/* Guide for E042 (ASCII upper case).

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
  - From a terminal: `tools/check-file verus/easy/E042_ascii_upper_case/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E042` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Verus basics (fn, requires/ensures, if/else and early return, u8, spec arithmetic on int).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries work on one u8 parameter c, read as an ASCII character (digits, hex digits).

// ==== Part R ==================================================================================

// R1 · a byte literal `b'0'` is a u8 constant (the character's ASCII code, here 48), usable in exec
// code and in specs. In spec code (requires, ensures, assert) a chained comparison
// `lo <= c <= hi` means `lo <= c && c <= hi`. Here it is a `requires`, so it is in the CONTEXT at
// the start of the body, and the exec subtraction `c - b'0'` (overflow-checked like any u8
// arithmetic) cannot go below 0.
fn r1_digit_value(c: u8) -> (d: u8)
    requires
        b'0' <= c <= b'9',  // ◀ R1
    ensures
        d <= 9,
        d + b'0' == c,
{
    // ? assert(b'0' == 48);
    // ? assert(b'a' - b'A' == 32);
    c - b'0'
}

// R2 · an exec test `if lo <= c && c <= hi { … }` changes the CONTEXT of each branch: inside it
// `lo <= c <= hi` is known, so `c - lo` cannot underflow; after it (the test was false)
// `!(lo <= c <= hi)` is known. Exec code has no chained comparisons: write the two halves with
// `&&`. Here: the value of a hex digit '0'..'9' or 'A'..'F', and 16 for any other byte.
fn r2_hex_value(c: u8) -> (r: u8)
    ensures
        b'0' <= c <= b'9' ==> r == c - b'0',
        b'A' <= c <= b'F' ==> r == c - b'A' + 10,
        !(b'0' <= c <= b'9') && !(b'A' <= c <= b'F') ==> r == 16,
{
    // ? if c <= b'9' { return c - b'0'; }
    if b'0' <= c && c <= b'9' { return c - b'0'; }  // ◀ R2
    // ? assert(!(b'0' <= c <= b'9'));
    if b'A' <= c && c <= b'F' { return c - b'A' + 10; }  // ◀ R2
    16
}

} // verus!
