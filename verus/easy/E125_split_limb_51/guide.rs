/* Guide for E125 (Split a wide limb at bit 51).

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
  - From a terminal: `tools/check-file verus/easy/E125_split_limb_51/guide.rs` verifies the file as
    it stands; `tools/guide_sync.py -v verus E125` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a page number and offset).
Assumed: Verus basics (fn, requires/ensures, u32/u64, spec fn, assert, tuples), by (bit_vector)
with a `requires` (E050, E108), widening to u128 (E083).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// pow2_12() is 2^12 = 4096, the size of a page. #[verifier::inline] makes every use of it the
// literal itself, so `page * pow2_12()` is a variable times a literal (linear), and the
// bit-vector solver reads it as a constant.
#[verifier::inline]
pub open spec fn pow2_12() -> int { 0x1000int }

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector) requires lo == x & m, hi == x >> k;` changes the CONTEXT. Outside
// `by (bit_vector)` the operators `&` and `>>` have no arithmetic meaning, so after
// `let lo = x & 0xff; let hi = x >> 8;` the verifier knows nothing about lo or hi. The bit-vector
// solver knows them exactly, but sees only the assert's own `requires`: name lo and hi there.
// Afterwards both facts of the split are known: lo < 2^8 and x == lo + hi * 2^8.
fn r1_split8(x: u32) -> (r: (u32, u32))
    ensures
        r.0 < 0x100,
        x == r.0 + r.1 * 0x100,
{
    let lo = x & 0xff;
    let hi = x >> 8;
    // ? assert(lo < 0x100);
    // ? assert(lo < 0x100 && x == lo + hi * 0x100) by (bit_vector);
    assert(lo < 0x100 && x == lo + hi * 0x100) by (bit_vector) requires lo == x & 0xff, hi == x >> 8;  // ◀ R1
    (lo, hi)
}

// R2 · inside `by (bit_vector)` a narrowing cast `e as u32` is exact: it keeps the low 32 bits of
// e and drops the rest. So `(x >> 4) as u32 == x >> 4` holds only when x >> 4 fits in 32 bits,
// that is x < 2^36. The function's `requires` says so, but the bit-vector solver does not see it:
// restating it in the assert's `requires` adds it to the GOAL LIST (it is proved where the assert
// stands) and makes it visible to the solver.
fn r2_cast_in_bv(x: u64) -> (h: u32)
    requires
        x < 0x10_0000_0000,
    ensures
        h == x >> 4,
{
    let h = (x >> 4) as u32;
    // ? assert(h == x >> 4);
    assert(h == x >> 4) by (bit_vector)
        requires
            h == (x >> 4) as u32,
            x < 0x10_0000_0000,  // ◀ R2
    ;
    h
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: split a 44-bit address into its offset in the page (the low 12 bits, a u16)
// and its page number (addr >> 12, a u32). One bit_vector assert proves both postconditions;
// its `requires` names each part (R1) and restates the bound on addr (R2). The inline constant
// pow2_12() is fine inside the assert.
fn w1_page_split(addr: u64) -> (r: (u16, u32))
    requires
        addr < 0x1000_0000_0000,
    ensures
        r.0 < pow2_12(),
        addr == r.0 + r.1 * pow2_12(),
{
    let off = (addr & 0xfff) as u16;
    let page = (addr >> 12) as u32;
    // ? assert(addr == off + page * pow2_12());
    assert(off < pow2_12() && addr == off + page * pow2_12()) by (bit_vector)
        requires
            off == (addr & 0xfff) as u16,  // ◀ W1
            page == (addr >> 12) as u32,  // ◀ W1
            addr < 0x1000_0000_0000,  // ◀ W1
    ;
    (off, page)
}

} // verus!
