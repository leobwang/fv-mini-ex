/* Guide for E112 (Sign-extend the I-type immediate).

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
  - From a terminal: `tools/check-file verus/easy/E112_i_immediate_sign_extension/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E112` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (16-bit halfwords instead of
32-bit words; a 12-bit field in the LOW bits, sign-extended by a shift left then right).
Assumed: Verus basics (proof fn, requires/ensures, spec fn, u16/u32), and E107's
`assert(F) by (bit_vector) requires A;`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// s16(h): the two's-complement value of the 16-bit halfword h (h - 2^16 when bit 15 is 1).
pub open spec fn s16(h: u16) -> int {
    if h >= 0x8000 { h - 0x1_0000 } else { h as int }
}

// asr4(h): h read as an i16, shifted right 4 places arithmetically (bit 15 copied into the top
// 4 bits), read back as a u16.
pub open spec fn asr4(h: u16) -> u16 {
    (((h as i16) >> 4u16) as u16)
}

// sext12(h): the low 12 bits of h sign-extended to 16: shift them to the top, then shift back
// arithmetically, so bit 11 of h fills the top 4 bits.
pub open spec fn sext12(h: u16) -> u16 {
    ((((h << 4u16) as i16) >> 4u16) as u16)
}

// ==== Part R ==================================================================================

// R1 · a cast that does not fit (`h as i16` with h >= 2^15) changes the CONTEXT only inside
// bit_vector. There it is the same 16 bits read as signed, so bit 15 is the sign. The ordinary
// solver knows only that the result is some i16; it equals h only when h fits (h < 2^15).
proof fn r1_reinterpret(h: u16)
    requires
        h >= 0x8000,
    ensures
        (h as i16) < 0,
{
    // ? assert((h as i16) < 0);
    assert((h as i16) < 0i16) by (bit_vector) requires h >= 0x8000u16;  // ◀ R1
}

// R2 · a fact that holds in one case only is written `A ==> F` inside the bit-vector assert, and
// changes the CONTEXT for that case. Without the guard the solver must prove F for every h, and
// F is false for some. The case h < 2^15, where the cast fits, the ordinary solver does alone.
// (`>>` on an i16 is arithmetic: it copies bit 15 into the bits it shifts in.)
proof fn r2_guard(h: u16)
    ensures
        h >= 0x8000 ==> asr4(h) >= 0xF000,
{
    // ? assert(asr4(h) >= 0xF000u16) by (bit_vector);
    // ? assert(h < 0x8000 ==> asr4(h) == h >> 4u16);
    assert(h >= 0x8000u16 ==> asr4(h) >= 0xF000u16) by (bit_vector);  // ◀ R2
}

// R3 · a bridge fact `r == a + K` changes the CONTEXT of the ordinary solver usefully: `+` in spec
// code is int arithmetic (also inside bit_vector, where it does not wrap), so the ordinary solver
// can compute with it and unfold s16. The same value written `a | K` is true but opaque to it.
proof fn r3_sum(h: u16)
    requires
        h >= 0x8000,
    ensures
        s16(asr4(h)) == (h >> 4u16) as int - 4096,
{
    assert(asr4(h) == (h >> 4u16) | 0xF000u16) by (bit_vector) requires h >= 0x8000u16;
    // ? assert(s16(asr4(h)) == (h >> 4u16) as int - 4096);
    assert(asr4(h) == (h >> 4u16) + 0xF000u16) by (bit_vector) requires h >= 0x8000u16;  // ◀ R3
}

// R4 · a range fact `a < B` from bit_vector changes the CONTEXT: outside bit_vector, the value of
// a shift `h >> 4u16` or a mask `h & 0x0FFF` is unbounded beyond its type. A cast `(a + K) as u16`
// is then unknown, since a + K may not fit; with the range fact it fits and the cast is exact.
proof fn r4_range(h: u16)
    requires
        h >= 0x8000,
    ensures
        s16(asr4(h)) == (h >> 4u16) as int - 4096,
{
    assert(asr4(h) == ((h >> 4u16) + 0xF000u16) as u16) by (bit_vector) requires h >= 0x8000u16;
    // ? assert((h >> 4u16) < 0x1000);
    assert((h >> 4u16) < 0x1000u16) by (bit_vector);  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: the low 12 bits of h, sign-extended. Both cases need a bit-vector fact here,
// because the shift left makes even the non-negative case opaque. The negative case is a sum
// (R3); the non-negative case needs the range of the mask (R4) before s16 can unfold.
proof fn w1_low12(h: u16)
    ensures
        s16(sext12(h)) == (h & 0x0FFF) as int - (if h & 0x0800 != 0 { 4096int } else { 0int }),
{
    assert(h & 0x0800u16 == 0 ==> sext12(h) == h & 0x0FFFu16) by (bit_vector);  // ◀ W1
    assert(h & 0x0800u16 != 0 ==> sext12(h) == (h & 0x0FFFu16) + 0xF000u16) by (bit_vector);  // ◀ W1
    assert(h & 0x0FFFu16 < 0x1000u16) by (bit_vector);  // ◀ W1
}

} // verus!
