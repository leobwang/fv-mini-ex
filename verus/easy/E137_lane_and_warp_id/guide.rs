/* Guide for E137 (Lane and warp id by bit operations).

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
  - From a terminal: `tools/check-file verus/easy/E137_lane_and_warp_id/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E137` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (8-thread groups and a 16x16
block instead of 32-lane warps).
Assumed: Verus basics (fn, requires/ensures, u32, tuples), and E029's `assert(F) by (bit_vector);`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec fns. The objects are thread indices x: u32 cut into groups of 8 = 2^3 threads: group
// x >> 3 (drop the low 3 bits) and position x & 7 (keep them; 7 = 2^3 - 1). In W1, thread t of a
// 2D block of 16 x 16 threads stored row by row: row t >> 4 and column t & 15.

// ==== Part R ==================================================================================

// R1 · `assert(x >> 3 == x / 8) by (bit_vector);` changes the CONTEXT: it bridges the shift to a
// division. The ordinary solver knows nothing about >>, but it does know / and % by a literal:
// x == (x / 8) * 8 + x % 8 and 0 <= x % 8 < 8 come for free (a probe below). So one bit-vector
// fact, "shift right by k is division by 2^k", turns every question about x >> 3 into linear
// arithmetic, and the ordinary solver does the rest.
fn r1_group(x: u32) -> (g: u32)
    ensures
        g * 8 <= x,
        x < g * 8 + 8,
{
    // ? assert(x >> 3 == x / 8);
    assert(x >> 3 == x / 8) by (bit_vector);  // ◀ R1
    // ? assert(x == (x / 8) * 8 + x % 8);
    // ? assert(x >> 8 == x / 8) by (bit_vector);
    x >> 3
}

// R2 · `assert(x & 7 == x % 8) by (bit_vector);` changes the CONTEXT: it bridges the mask to a
// remainder. A mask of k one-bits, 2^k - 1, keeps the low k bits, which is the remainder mod 2^k.
// Without the bridge the ordinary solver cannot even show x & 7 < 8. With it, the bound is a fact
// about % 8.
fn r2_position(x: u32) -> (p: u32)
    ensures
        p < 8,
        p == x % 8,
{
    // ? assert(x & 7 < 8);
    assert(x & 7 == x % 8) by (bit_vector);  // ◀ R2
    // ? assert(x & 8 == x % 8) by (bit_vector);
    x & 7
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 on a pair: thread t of a 16 x 16 block (t < 256) is at row t >> 4, column t & 15.
// Bridge both bit operations to / 16 and % 16; then the bounds (with the `requires`) and
// t == row * 16 + col are linear facts. The bit-vector solver does not see the `requires`: a
// bound proved inside `by (bit_vector)` needs its own `requires` line (the probes).
fn w1_row_col(t: u32) -> (rc: (u32, u32))
    requires
        t < 256,
    ensures
        rc.0 < 16,
        rc.1 < 16,
        t as int == rc.0 as int * 16 + rc.1 as int,
{
    assert(t >> 4 == t / 16) by (bit_vector);  // ◀ W1
    assert(t & 15 == t % 16) by (bit_vector);  // ◀ W1
    // ? assert(t >> 4 < 16) by (bit_vector);
    // ? assert(t >> 4 < 16) by (bit_vector) requires t < 256;
    // ? assert(t == (t >> 4) * 16 + (t & 15)) by (bit_vector);
    (t >> 4, t & 15)
}

} // verus!
