/* Guide for E113 (Split a virtual address).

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
  - From a terminal: `tools/check-file verus/easy/E113_va_split_indices/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E113` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a 32-bit i386 address).
Assumed: Verus basics (fn, requires/ensures, u16/u32/u64, spec fn, assert, tuples),
by (bit_vector) (E029).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// join(hi, lo) = hi * 2^8 + lo: a 16-bit word from its high byte hi and its low byte lo.
spec fn join(hi: u16, lo: u16) -> nat { hi as nat * 0x100 + lo as nat }

// join3(d, t, o) = d * 2^22 + t * 2^12 + o: a 32-bit i386 virtual address (2-level paging, 4 KiB
// pages) from its page-directory index d (bits 31..22), its page-table index t (bits 21..12) and
// its byte offset o in the page (bits 11..0).
spec fn join3(d: u32, t: u32, o: u32) -> nat { d as nat * 0x40_0000 + t as nat * 0x1000 + o as nat }

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector);` changes the GOAL: the bit-vector solver proves F about
// fixed-width values, where `>>`, `&` (and `+ - * / %`) mean exactly what the machine does.
// Outside it, `>>` and `&` have no arithmetic meaning. F may call a spec fn such as join: the
// solver unfolds its body. Afterwards F is known, so the postcondition follows.
fn r1_bytes(w: u16) -> (r: (u16, u16))
    ensures
        w == join(r.0, r.1),
{
    // ? assert(w == join(w >> 8, w & 0xff));
    proof { assert(w == join(w >> 8, w & 0xff)) by (bit_vector); }  // ◀ R1
    (w >> 8, w & 0xff)
}

// R2 · `requires` on a bit_vector assert changes the GOAL LIST. The solver sees nothing but F and
// the assert's own `requires`: not the `let` lines above it, not the function's `requires`. To it,
// a `let`-bound name is an arbitrary value until a `requires` line says what it is. Each such line
// is first a goal where the assert stands (there the `let` proves it), then a fact for the solver.
fn r2_named(w: u16) -> (r: (u16, u16))
    ensures
        w == join(r.0, r.1),
        r.1 < 0x100,
{
    let hi = w >> 8;
    let lo = w & 0xff;
    // ? assert(lo < 0x100);
    assert(w == join(hi, lo) && lo < 0x100) by (bit_vector)
        requires
            hi == w >> 8,  // ◀ R2
            lo == w & 0xff,  // ◀ R2
    ;
    (hi, lo)
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: split a 32-bit i386 address into its directory index (the top 10 bits, a shift),
// its table index (a shift, then the 10-bit mask 0x3ff) and its offset (the 12-bit mask 0xfff).
// One bit_vector assert proves every postcondition; its `requires` names each field.
fn w1_i386_split(va: u32) -> (r: (u32, u32, u32))
    ensures
        r.1 < 0x400,
        r.2 < 0x1000,
        va == join3(r.0, r.1, r.2),
{
    let d = va >> 22;
    let t = (va >> 12) & 0x3ff;
    let o = va & 0xfff;
    // ? assert(va == join3(d, t, o));
    assert(t < 0x400 && o < 0x1000 && va == join3(d, t, o)) by (bit_vector)
        requires
            d == va >> 22,  // ◀ W1
            t == (va >> 12) & 0x3ff,  // ◀ W1
            o == va & 0xfff,  // ◀ W1
    ;
    (d, t, o)
}

} // verus!
