/* Guide for E134 (PSN addition by masking).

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
  - From a terminal: `tools/check-file verus/easy/E134_psn_add_mask/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E134` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (12-bit sequence numbers in a
16-bit register, instead of 24-bit PSNs in a 32-bit one).
Assumed: Verus basics (proof fn, requires/ensures, assert), u16/u32, spec arithmetic on int, and
`assert(F) by (bit_vector);` for facts about & (E029).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec fns: the objects are 16-bit registers x, y (and a, b), their 16-bit wrapping sum
// add(x, y), and the low 12 bits of a register, r & 0xFFF (0xFFF = 2^12 - 1, 0x1000 = 2^12).

// ==== Part R ==================================================================================

// R1 · `add(x, y)` (vstd prelude, spec code) is the sum as the machine computes it: x + y reduced
// mod 2^16 for u16 operands (mod 2^32 for u32). It changes the CONTEXT: the ordinary solver knows
// add(x, y) == (x + y) % 0x1_0000, and so add(x, y) == x + y whenever the facts it has rule out a
// wrap, here the requires. Without them it cannot: the ✔/✘ tree writes add(x, y) as
// clip(u16, x + y). (A plain `x + y` in spec code is an int and never wraps.)
proof fn r1_add_no_wrap(x: u16, y: u16)
    requires
        x < 0x8000,  // ◀ R1
        y < 0x8000,
    ensures
        add(x, y) == x + y,
{
    // ? assert(add(x, y) == (x + y) % 0x1_0000);
}

// R2 · `assert(F) by (bit_vector);` with add inside F changes the GOAL: F goes to the bit-vector
// solver, which knows what & does and reads add(x, y) at the operands' width (16 bits, wrapping)
// while it reads x + y as the true sum. It sees F ALONE, so a fact that holds for every x and y,
// like "the low 12 bits are the remainder mod 2^12", is the kind it proves.
proof fn r2_mask(x: u16, y: u16)
    ensures
        add(x, y) & 0xFFF == add(x, y) % 0x1000,
{
    // ? assert(add(x, y) & 0xFFF == add(x, y) % 0x1000);
    assert(add(x, y) & 0xFFF == add(x, y) % 0x1000) by (bit_vector);  // ◀ R2
    // ? assert(add(x, y) == x + y) by (bit_vector);
}

// ==== Part W ==================================================================================

// W1 · R2 + R1: add two 12-bit sequence numbers in a 16-bit register and mask; the result is the
// sum, minus 2^12 when it reaches 2^12. Split the work: the bit-vector solver proves the bit fact
// about the 16-bit value add(a, b) (R2); the ordinary solver gets add(a, b) == a + b from the
// requires (R1) and turns the remainder into the if by itself.
proof fn w1_seq12_add(a: u16, b: u16)
    requires
        a < 0x1000,
        b < 0x1000,
    ensures
        add(a, b) & 0xFFF == if a + b < 0x1000 { a + b } else { a + b - 0x1000 },
{
    // ? assert(add(a, b) == a + b);
    // ? assert(add(a, b) == a + b) by (bit_vector);
    // ? assert(add(a, b) == a + b) by (bit_vector) requires a < 0x1000, b < 0x1000;
    assert(add(a, b) & 0xFFF == add(a, b) % 0x1000) by (bit_vector);  // ◀ W1
}

} // verus!
