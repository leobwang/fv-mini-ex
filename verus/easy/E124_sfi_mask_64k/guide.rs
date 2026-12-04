/* Guide for E124 (SFI address masking).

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
  - From a terminal: `tools/check-file verus/easy/E124_sfi_mask_64k/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E124` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (u32 addresses instead of
u64; a 256-byte region and a 4 KiB page instead of a 64 KiB sandbox).
Assumed: Verus basics (fn, requires/ensures, let, u32/u64), and E107's
`assert(F) by (bit_vector) requires A;`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Addresses are u32 words. A region of 256 addresses starts at lo and ends at lo + 0xFF. The
// mask 0xFF has eight 1s, so x & 0xFF keeps the low 8 bits of x: its offset inside an aligned
// block of 256. lo is aligned when its own low 8 bits are 0, lo & 0xFF == 0.

// ==== Part R ==================================================================================

// R1 · a low mask `x & 0xFF` changes the CONTEXT only through the bit-vector solver: the
// ordinary solver does not know what & computes, so even "x & 0xFF is below 0x100" is unknown to
// it. `assert(x & 0xFF < 0x100) by (bit_vector);` proves it for every x, and afterwards the
// ordinary solver has the fact.
fn r1_offset(x: u32) -> (r: u32)
    ensures
        r < 0x100,
{
    // ? assert(x & 0xFF < 0x100);
    assert(x & 0xFF < 0x100) by (bit_vector);  // ◀ R1
    x & 0xFF
}

// R2 · `lo | off` in place of `lo + off` changes the GOAL LIST: an exec `+` adds an overflow goal,
// an exec `|` adds none (its result always fits). The bit-vector solver knows lo <= lo | off and
// lo | off <= lo + off, so with off <= 0xFF the result stays below lo + 0x100. Spec arithmetic in
// the fact, `lo + 0x100`, is on int even inside a bit-vector assert: it does not wrap at 2^32.
fn r2_or(lo: u32, x: u32) -> (r: u32)
    ensures
        lo <= r < lo + 0x100,
{
    // ? let bad = lo + (x & 0xFF);
    let r = lo | (x & 0xFF);
    assert(lo <= r < lo + 0x100) by (bit_vector) requires r == lo | (x & 0xFF);  // ◀ R2
    // ? assert(lo + 0x100 > lo) by (bit_vector);
    r
}

// R3 · an alignment hypothesis `lo & 0xFF == 0` in the assert's `requires` changes the GOAL: with
// it, an address x already in the region, lo <= x < lo + 0x100, is mapped to itself. The fact is
// an implication (==>), which the bit-vector solver proves like any other. Without alignment it
// is false: lo = 0x0F, x = 0x10 is in the region but lo | (x & 0xFF) == 0x1F.
fn r3_identity(lo: u32, x: u32) -> (r: u32)
    requires
        lo & 0xFF == 0,
    ensures
        (lo <= x < lo + 0x100) ==> r == x,
{
    let r = lo | (x & 0xFF);
    assert(lo <= x < lo + 0x100 ==> r == x) by (bit_vector)
        requires
            r == lo | (x & 0xFF),
            lo & 0xFF == 0,  // ◀ R3
    ;
    // ? assert((0x0Fu32 | (0x10u32 & 0xFF)) == 0x1F) by (bit_vector);
    r
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: force x into the 4 KiB page that starts at the aligned address lo (mask
// 0xFFF, twelve 1s). One bit-vector assert proves both postconditions, joined with &&. It needs
// two hypotheses: what r is, and that lo is aligned.
fn w1_page(lo: u32, x: u32) -> (r: u32)
    requires
        lo & 0xFFF == 0,
    ensures
        lo <= r < lo + 0x1000,
        (lo <= x < lo + 0x1000) ==> r == x,
{
    let r = lo | (x & 0xFFF);
    assert(lo <= r < lo + 0x1000 && (lo <= x < lo + 0x1000 ==> r == x)) by (bit_vector)
        requires
            r == lo | (x & 0xFFF),  // ◀ W1
            lo & 0xFFF == 0,  // ◀ W1
    ;
    r
}

} // verus!
