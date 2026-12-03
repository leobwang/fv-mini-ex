/* Guide for E005 (Saturating add).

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
  - From a terminal: `tools/check-file verus/easy/E005_saturating_add/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E005` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Verus basics (fn, requires/ensures, if/else, u32/u64, spec arithmetic on int).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries work on plain u32 parameters (a capacity, an amount used, a length).

// ==== Part R ==================================================================================

// R1 · an exec subtraction `c - y` on an unsigned type adds an UNDERFLOW goal to the GOAL LIST:
// the result must not go below 0, so the CONTEXT must contain y <= c. Here a `requires` supplies
// it. When c is the type's maximum, as in `u32::MAX - y`, y <= c holds for every y of that type,
// so that subtraction never underflows and needs no `requires` at all.
fn r1_room(cap: u32, used: u32) -> (r: u32)
    requires
        used <= cap,  // ◀ R1
    ensures
        r == cap - used,
{
    // ? let bad: u32 = used - cap;
    // ? let full: u32 = u32::MAX - used;
    cap - used
}

// R2 · a test that cannot overflow, in front of an exec `+`, changes the CONTEXT of each branch.
// `x + y <= c` computed in exec code is itself an overflowing `+`. Moved to the other side,
// `y <= c - x` is safe by R1, and it means the same thing; after it the branch that adds knows
// x + y <= c (as ints), so the `+` cannot overflow, and the code after the branch knows
// x + y > c. Here a buffer of length len and capacity cap grows by n only when it fits; otherwise
// it stays as is.
fn r2_try_grow(len: u32, n: u32, cap: u32) -> (r: u32)
    requires
        len <= cap,
    ensures
        len + n <= cap ==> r == len + n,
        len + n > cap ==> r == len,
{
    // ? if len + n <= cap { return len + n; }
    if n <= cap - len { return len + n; }  // ◀ R2
    // ? assert(len + n > cap);
    len
}

} // verus!
