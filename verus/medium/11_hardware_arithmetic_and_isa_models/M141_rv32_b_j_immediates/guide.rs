/* Guide for M141 (RISC-V B- and J-type immediates).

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
  - From a terminal: `tools/check-file verus/medium/11_hardware_arithmetic_and_isa_models/M141_rv32_b_j_immediates/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M141` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (16-bit RGB555 pixels whose
colour channels are packed, swapped and unpacked; no instruction words, no offsets).
Assumed: Verus basics (fn, proof fn, requires/ensures, spec fn, u16/u32), E111's
`assert(F) by (bit_vector) requires A;` with every wire restated in A, and E112's signed().
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// An RGB555 pixel px: u16 packs three 5-bit colour channels: blue in bits 4..0, green in bits
// 9..5, red in bits 14..10. Bit 15 is unused and should be 0. Each channel is read as an int.
pub open spec fn red(px: u16) -> int {
    ((px >> 10u16) & 0x1Fu16) as int
}

pub open spec fn green(px: u16) -> int {
    ((px >> 5u16) & 0x1Fu16) as int
}

pub open spec fn blue(px: u16) -> int {
    (px & 0x1Fu16) as int
}

// s16(h): the two's-complement value of the halfword h (h - 2^16 when bit 15 is 1).
pub open spec fn s16(h: u16) -> int {
    if h >= 0x8000 { h - 0x1_0000 } else { h as int }
}

// ==== Part R ==================================================================================

// R1 · an int-valued spec fn inside `by (bit_vector)` changes the GOAL: the bit-vector solver
// unfolds every non-recursive spec fn in the fact, also one that returns an int (`as int`, `+`,
// `*` by a literal, `if`), and does that int arithmetic exactly, without wrapping. So a whole
// clause that weighs bit fields as numbers can be one bit-vector fact, with no bridge facts for
// the ordinary solver. The ordinary solver alone knows nothing about `>>` and `&`.
proof fn r1_low_channels(px: u16)
    ensures
        32 * green(px) + blue(px) == (px & 0x3FFu16) as int,
{
    // ? assert(32 * green(px) + blue(px) == (px & 0x3FFu16) as int);
    // ? assert(s16(px | 0x8000u16) < 0) by (bit_vector);
    assert(32 * green(px) + blue(px) == (px & 0x3FFu16) as int) by (bit_vector);  // ◀ R1
}

// R2 · one bit-vector fact per field changes the GOAL LIST: a fact about one field fails alone,
// so a failure names the field. A single fact about all fields says only "something is wrong".
// Here q is px with red and blue swapped; each clause gets its own fact.
proof fn r2_swap_fields(px: u16, q: u16)
    requires
        q == ((px & 0x1Fu16) << 10u16) | (px & 0x3E0u16) | ((px >> 10u16) & 0x1Fu16),
    ensures
        red(q) == blue(px),
        green(q) == green(px),
        blue(q) == red(px),
{
    // ? assert(red(q) == red(px)) by (bit_vector) requires q == ((px & 0x1Fu16) << 10u16) | (px & 0x3E0u16) | ((px >> 10u16) & 0x1Fu16);
    assert(red(q) == blue(px)) by (bit_vector) requires q == ((px & 0x1Fu16) << 10u16) | (px & 0x3E0u16) | ((px >> 10u16) & 0x1Fu16);  // ◀ R2
    assert(green(q) == green(px)) by (bit_vector) requires q == ((px & 0x1Fu16) << 10u16) | (px & 0x3E0u16) | ((px >> 10u16) & 0x1Fu16);  // ◀ R2
    assert(blue(q) == red(px)) by (bit_vector) requires q == ((px & 0x1Fu16) << 10u16) | (px & 0x3E0u16) | ((px >> 10u16) & 0x1Fu16);  // ◀ R2
}

// R3 · `requires` copied from the fn into the bit-vector fact change its GOAL LIST: the fn's own
// requires never reach the bit-vector solver, and a fact that holds only under them is false
// without them. Copy them as they are: s16 (an int-valued spec fn, R1) is fine there. Each one
// is first a goal at the assert, which the fn's requires prove. Here: a halfword whose signed
// value fits in a byte has its top 9 bits all equal.
proof fn r3_fits_byte(h: u16)
    requires
        -128 <= s16(h) < 128,
    ensures
        h >> 7u16 == 0 || h >> 7u16 == 0x1FF,
{
    // ? assert(h >> 7u16 == 0u16 || h >> 7u16 == 0x1FFu16) by (bit_vector);
    assert(h >> 7u16 == 0u16 || h >> 7u16 == 0x1FFu16) by (bit_vector) requires -128 <= s16(h) < 128;  // ◀ R3
}

// ==== Part W ==================================================================================

// W1 · R1 + E111: the pixel with red and blue swapped (RGB555 to BGR555), its value stated as
// the channels of px weighed as numbers. Each channel is kept with a mask and shifted to its new
// place; green does not move. The clause itself is the bit-vector fact (R1), and its requires
// restate the `let` (E111's construct). This is the shape of a decoder.
fn w1_to_bgr(px: u16) -> (q: u16)
    ensures
        q as int == 1024 * blue(px) + 32 * green(px) + red(px),
{
    let q = ((px & 0x1Fu16) << 10u16) | (px & 0x3E0u16) | ((px >> 10u16) & 0x1Fu16);
    // ? proof { assert(q as int == 1024 * blue(px) + 32 * green(px) + red(px)) by (bit_vector); }
    proof { assert(q as int == 1024 * blue(px) + 32 * green(px) + red(px)) by (bit_vector) requires q == ((px & 0x1Fu16) << 10u16) | (px & 0x3E0u16) | ((px >> 10u16) & 0x1Fu16); }  // ◀ W1
    q
}

// W2 · R1 + R3: pack three channels into a pixel. Each channel is shifted to its place and the
// pieces are joined with `|`; nothing goes into bit 15, so it is 0. One bit-vector fact proves
// all four clauses: its requires restate the `let` (E111) and copy the fn's requires (R3). This
// is the shape of an encoder.
fn w2_pack(r: u16, g: u16, b: u16) -> (px: u16)
    requires
        r < 32,
        g < 32,
        b < 32,
    ensures
        red(px) == r,
        green(px) == g,
        blue(px) == b,
        px & 0x8000 == 0,
{
    let px = (r << 10u16) | (g << 5u16) | b;
    proof {
        assert(red(px) == r && green(px) == g && blue(px) == b && px & 0x8000u16 == 0u16) by (bit_vector)
            requires
                px == (r << 10u16) | (g << 5u16) | b,  // ◀ W2
                r < 32u16 && g < 32u16 && b < 32u16,  // ◀ W2
        ;
    }
    px
}

} // verus!
