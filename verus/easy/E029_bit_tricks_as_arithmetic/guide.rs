/* Guide for E029 (Bit tricks as arithmetic).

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
  - From a terminal: `tools/check-file verus/easy/E029_bit_tricks_as_arithmetic/guide.rs` verifies the
    file as it stands; `tools/guide_sync.py -v verus E029` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (u32 instead of u64, the low byte
and the low 3 bits instead of the low bit).
Assumed: Verus basics (proof fn, ensures, assert), u32/u64, and that spec arithmetic is on int.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec fns: the objects are a u32 word x, its low byte x & 0xFF, and x with its low 3 bits
// cleared, x & 0xFFFF_FFF8.

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector);` changes the GOAL: F is proved by the bit-vector solver, which
// sees x as 32 bits and knows what &, |, ^, !, <<, >> do to them, along with +, -, *, /, % and
// comparisons. The ordinary solver knows almost nothing about & or >>: it cannot even show
// x & 0xFF < 256. The bit-vector solver sees F ALONE (no requires, no earlier facts), and it
// decides F: a false F fails. Afterwards F is known to the ordinary solver for the lines below.
proof fn r1_low_byte(x: u32)
    ensures
        x & 0xFF == x % 256,
{
    // ? assert(x & 0xFF == x % 256);
    assert(x & 0xFF == x % 256) by (bit_vector);  // ◀ R1
    // ? assert(x & 0xFF < 256);
    // ? assert((x + 1) as u32 > x) by (bit_vector);
}

// ==== Part W ==================================================================================

// W1 · R1, then ordinary arithmetic: clearing the low 3 bits of x rounds it down to a multiple of
// 8. One bit_vector assert says what the mask computes, x - x % 8; the ordinary solver derives
// all three postconditions from that one fact.
proof fn w1_align_down(x: u32)
    ensures
        (x & 0xFFFF_FFF8) % 8 == 0,
        x & 0xFFFF_FFF8 <= x,
        x - (x & 0xFFFF_FFF8) < 8,
{
    // ? assert(x & 0xFFFF_FFF8 <= x);
    assert(x & 0xFFFF_FFF8 == x - x % 8) by (bit_vector);  // ◀ W1
}

} // verus!
