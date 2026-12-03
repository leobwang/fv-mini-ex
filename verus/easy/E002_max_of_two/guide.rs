/* Guide for E002 (Max of two).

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
  - From a terminal: `tools/check-file verus/easy/E002_max_of_two/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E002` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no maximum, no minimum).
Assumed: Verus basics (exec fn, requires/ensures, u8/i64, assert), and E001 (an exec `-` or `+`
must stay in its type's range).
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · `if c { e1 } else { e2 }` is an EXPRESSION with a value (both branches have the same type),
// and it changes the CONTEXT: each branch is checked with c (resp. !c) added to the context. Here
// that is what makes the `r - 1` inside the else branch safe: there r is odd, so r >= 1. After the
// `if` the verifier does not know which branch ran, only that r is one of the two branch values.
// Round x down to an even number.
fn r1_round_even(x: u8) -> (r: u8)
    ensures
        r % 2 == 0,
        r <= x,
        x <= r + 1,
{
    let mut r: u8 = x;
    // ? let bad: u8 = x - 1;
    r = if r % 2 == 0 { r } else { r - 1 };  // ◀ R1
    // ? assert(r == x || r == x - 1);
    r
}

// R2 · `ensures A, B || C` changes the GOAL LIST: the comma-separated clauses are and-ed (each is
// its own goal), and a clause `B || C` holds when either side does, so each branch of an `if` may
// prove a different side. For a CALLER the ensures is all it knows about the result: here it
// learns "r is x or r is y" without knowing which, and that is still enough when x and y share a
// property. r2_pick (it holds the step) returns x if c holds, otherwise y; r2_caller uses it.
fn r2_pick(c: bool, x: u8, y: u8) -> (r: u8)
    ensures
        c ==> r == x,
        r == x || r == y,  // ◀ R2
{
    if c { x } else { y }
}

fn r2_caller(x: u8, y: u8)
    requires
        x % 2 == 0,
        y % 2 == 0,
{
    let r = r2_pick(x < y, x, y);
    // ? assert(r == y);
    assert(r % 2 == 0);
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: return an even one of x and y, given that at least one is even. The `||` sits in
// `requires` this time: in the else branch the verifier knows x is odd (R1), so the requires leaves
// only y even.
fn w1_even_of(x: u8, y: u8) -> (r: u8)
    requires
        x % 2 == 0 || y % 2 == 0,  // ◀ W1
    ensures
        r % 2 == 0,
        r == x || r == y,
{
    if x % 2 == 0 { x } else { y }
}

} // verus!
