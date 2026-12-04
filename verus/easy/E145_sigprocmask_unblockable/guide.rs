/* Guide for E145 (SIGKILL and SIGSTOP cannot be blocked).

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
  - From a terminal: `tools/check-file verus/easy/E145_sigprocmask_unblockable/guide.rs` verifies the
    file as it stands; `tools/guide_sync.py -v verus E145` runs every experiment and prints what it
    says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a u32 word of 32 interrupt
lines instead of a u64 signal mask; lines that can never be disabled instead of signals that can
never be blocked).
Assumed: Verus basics (fn, requires/ensures, let, u32/u64, spec fn), and E107's
`assert(F) by (bit_vector) requires A;` with a forall over bit positions inside F.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A device has 32 interrupt lines, numbered 1 to 32. A u32 word w says which are enabled: line n
// is bit n - 1 of w (bit 0 is the least significant). on(w, k): bit k of w is 1.
pub open spec fn on(w: u32, k: u32) -> bool {
    (w >> k) & 1 == 1
}

// ==== Part R ==================================================================================

// R1 · a constant mask built from line numbers changes the CONTEXT only through the bit-vector
// solver. Line n is bit n - 1, so lines 3 and 6 are (1u32 << 2) | (1u32 << 5), which is 0x24.
// The ordinary solver does not know what `<<` and `|` compute, even on literals; a bit_vector
// assert of the value makes it known.
fn r1_mask() -> (m: u32)
    ensures
        m == 0x24,
{
    let m = (1u32 << 2) | (1u32 << 5);
    // ? assert(m == 0x24);
    // ? assert((1u32 << 3) | (1u32 << 6) == 0x24) by (bit_vector);
    assert((1u32 << 2) | (1u32 << 5) == 0x24) by (bit_vector);  // ◀ R1
    m
}

// R2 · `x & !m` keeps the bits of x outside m, and `x | y` has the bits of either. As a per-bit
// fact over all positions j, `on(r, j) <==> on(x, j) && j != 2 && j != 5`, it changes the
// CONTEXT: the bit-vector solver proves it from its own `requires` (what r is), and afterwards
// the forall is known to the ordinary solver.
fn r2_clear(x: u32) -> (r: u32)
    ensures
        forall|j: u32| j < 32 ==> (on(r, j) <==> on(x, j) && j != 2 && j != 5),
{
    let r = x & !0x24u32;
    // ? assert(forall|j: u32| j < 32 ==> (on(r, j) <==> on(x, j) && j != 2 && j != 5)) by (bit_vector);
    assert(forall|j: u32| j < 32 ==> (on(r, j) <==> on(x, j) && j != 2 && j != 5)) by (bit_vector) requires r == x & !0x24u32;  // ◀ R2
    r
}

// R3 · `<==>` per bit changes the GOAL LIST: two goals for every bit j, "every bit of r is
// allowed" (==>) and "every allowed bit is in r" (<==). Together they pin r down exactly. A union
// that forgets to clear the mask meets the second goal and fails the first.
fn r3_union(x: u32, y: u32) -> (r: u32)
    ensures
        forall|j: u32| j < 32 ==> (on(r, j) <==> on(x, j) || on(y, j)),
{
    let r = x | y;
    // ? assert(forall|j: u32| j < 32 ==> (on(r, j) <==> (on(x, j) || on(y, j)) && j != 2)) by (bit_vector) requires r == x | y;
    // ? assert(forall|j: u32| j < 32 ==> ((on(x, j) || on(y, j)) && j != 2 ==> on(r, j))) by (bit_vector) requires r == x | y;
    assert(forall|j: u32| j < 32 ==> (on(r, j) <==> on(x, j) || on(y, j))) by (bit_vector) requires r == x | y;  // ◀ R3
    r
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: disable the lines in y, except that lines 1 and 2 (bits 0 and 1, the mask
// (1u32 << 0) | (1u32 << 1)) always stay enabled. One bit_vector assert proves the per-bit <==>
// for every j; its `requires` says what r is, the mask written as in the code.
fn w1_disable(x: u32, y: u32) -> (r: u32)
    ensures
        forall|j: u32| j < 32 ==> (on(r, j) <==> (on(x, j) && !on(y, j)) || j == 0 || j == 1),
{
    let r = (x & !y) | ((1u32 << 0) | (1u32 << 1));
    // ? assert(forall|j: u32| j < 32 ==> (on(r, j) <==> (on(x, j) && !on(y, j)) || j == 1 || j == 2)) by (bit_vector) requires r == (x & !y) | ((1u32 << 0) | (1u32 << 1));
    assert(forall|j: u32| j < 32 ==> (on(r, j) <==> (on(x, j) && !on(y, j)) || j == 0 || j == 1)) by (bit_vector) requires r == (x & !y) | ((1u32 << 0) | (1u32 << 1));  // ◀ W1
    r
}

} // verus!
