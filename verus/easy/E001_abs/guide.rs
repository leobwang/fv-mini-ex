/* Guide for E001 (Absolute value).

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
  - From a terminal: `tools/check-file verus/easy/E001_abs/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E001` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (no absolute value).
Assumed: Rust basics (fn, integer types such as u8/i8/i64, if/else). cheatsheet.md and this file
introduce everything Verus-specific. Verified code sits inside `verus! { … }`. A signature
`fn f(x: i8) -> (r: i8)` names the result `r`; `ensures Q` is a postcondition: Q must hold of `r`
on every path to the end. EXEC code is the function body, the code that runs; SPEC code is
requires/ensures/assert, which only the verifier reads.
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · `requires P` changes the CONTEXT: P is known from the first line of the body on (and every
// caller must prove it). Exec arithmetic (in the body, the code that runs) adds an OVERFLOW goal to the GOAL LIST: `-x` on i8 must
// stay in -128 ..= 127, and -(-128) == 128 does not fit. So `-x` needs a fact that rules out the
// smallest value, and a `requires` is where such a fact comes from. In spec code (requires,
// ensures, assert) arithmetic is on mathematical int: `-x` there never overflows.
fn r1_negate(x: i8) -> (r: i8)
    requires x > -128,  // ◀ R1
    ensures r == -x,
{
    // ? assert(-x <= 127);
    // ? let bad: i8 = x + 1;
    -x
}

// R2 · `if c { … }` changes the CONTEXT: inside the braces c is known, and when that branch ends
// in `return`, the code after the `if` knows !c. The same holds for an if-expression
// `if c { a } else { b }` (in Rust `if` has a value, and as the last line it is the result): c is
// known in `a`, !c in `b`. Every path to the end is a return, and must meet every `ensures` clause.
fn r2_monus(a: u8, b: u8) -> (r: u8)
    ensures r <= a,
{
    // ? assert(a >= b);
    if a < b {
        return 0;  // ◀ R2
    }
    // ? assert(b <= a);
    a - b
}

} // verus!
