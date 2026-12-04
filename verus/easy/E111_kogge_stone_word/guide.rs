/* Guide for E111 (32-bit Kogge-Stone in one bit_vector call).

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
  - From a terminal: `tools/check-file verus/easy/E111_kogge_stone_word/guide.rs` verifies the file
    as it stands; `tools/guide_sync.py -v verus E111` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (16-bit words, and two rounds of
carry-save addition instead of a prefix network).
Assumed: Verus basics (proof fn, requires/ensures, assert), u16/u32, spec arithmetic on int, and
E029 (`assert(F) by (bit_vector);`).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Words are u16. wrap16(x) is the low 16 bits of the integer x, as a u16: the meaning of a 16-bit
// result, as wrap is for 32 bits in the exercise. A circuit is a proof fn whose parameters are its
// wires and whose requires are the wire equations.
spec fn wrap16(x: int) -> u16 {
    (x % 0x1_0000) as u16
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector) requires A;` changes the GOAL LIST, then the GOAL: each wire
// equation in A is first a goal at that point (here proved from the fn's requires), then the
// bit-vector solver proves F from A ALONE. The fn's own requires never reach it, so every wire
// that F depends on, back to the inputs a and b, must be restated in A. A `let` name is no
// different: its definition must be in A too. Here g is the generate word and p the propagate
// word of a and b: no bit does both.
proof fn r1_generate_propagate(a: u16, b: u16, g: u16, p: u16)
    requires
        g == a & b,
        p == a ^ b,
    ensures
        g & p == 0,
{
    // ? assert(g & p == 0);
    // ? assert(g & p == 0) by (bit_vector);
    // ? assert(g & p == 0) by (bit_vector) requires g == a & b;
    // ? assert(g & p == 0) by (bit_vector) requires g == a & b, p == a | b;
    // ? let q = a ^ b; assert(g & q == 0) by (bit_vector) requires g == a & b;
    assert(g & p == 0) by (bit_vector) requires g == a & b, p == a ^ b;  // ◀ R1
}

// R2 · `wrap16(e)` inside a bit_vector fact changes the GOAL: the bit-vector solver unfolds the
// spec fn and checks the fact with e % 2^16, so the fact can be stated in the same terms as an
// ensures that uses wrap16. `(e) as u16` means the same to the bit-vector solver, but outside it
// the ordinary solver knows the value of `as u16` only when e fits in a u16: it cannot show that
// it equals wrap16(e). Here: shifting left by one doubles, modulo 2^16.
proof fn r2_wrap(x: u16)
    ensures
        x << 1u16 == wrap16(2 * x),
{
    // ? assert(x << 1u16 == (2 * x) as u16) by (bit_vector);
    assert(x << 1u16 == wrap16(2 * x)) by (bit_vector);  // ◀ R2
    // ? assert(wrap16(2 * x) == (2 * x) as u16);
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: two rounds of carry-save addition. A round replaces (a, b) by their carry-less
// sum s = a ^ b and their carries c = (a & b) << 1; the 16-bit total stays the same, because
// the carry out of bit 15 is lost on both sides. One bit_vector assert proves the two-round
// network: its requires list every wire of both rounds, its fact is stated with wrap16.
proof fn w1_carry_save(a: u16, b: u16, s1: u16, c1: u16, s2: u16, c2: u16)
    requires
        s1 == a ^ b,
        c1 == (a & b) << 1u16,
        s2 == s1 ^ c1,
        c2 == (s1 & c1) << 1u16,
    ensures
        wrap16(s2 + c2) == wrap16(a + b),
{
    // ? assert(wrap16(s2 + c2) == wrap16(a + b)) by (bit_vector) requires s2 == s1 ^ c1, c2 == (s1 & c1) << 1u16;
    assert(wrap16(s2 + c2) == wrap16(a + b)) by (bit_vector) requires s1 == a ^ b, c1 == (a & b) << 1u16, s2 == s1 ^ c1, c2 == (s1 & c1) << 1u16;  // ◀ W1
}

} // verus!
