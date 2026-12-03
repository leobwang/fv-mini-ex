/* Guide for E050 (Truncating cast).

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
  - From a terminal: `tools/check-file verus/easy/E050_truncating_cast/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E050` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no u16 word, no bytes).
Assumed: Verus basics (fn, requires/ensures, u8/u16/u32), E029 (assert(F) by (bit_vector)), and
E044 (an exec narrowing cast has a known value only when the value fits the target type).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec fns: the objects are a u32 word x and its low half, a u16.

// ==== Part R ==================================================================================

// R1 · `#[verifier::truncate] (e as T)` is a narrowing cast that keeps the low bits of e (here
// the low 16 of a u32). It changes the CONTEXT only a little: r is some T (0..=0xFFFF here), and
// r == e when e fits in T. For a larger e the verifier does not know the value at all: that
// 65536 truncates to 0 is unknown. The attribute says "this truncation is intended"; without it
// the cast verifies the same, and every failure near it adds the note "recommendation not met:
// value may be out of range of the target type".
fn r1_truncate(x: u32) -> (r: u16)
    ensures
        x <= 0xFFFF ==> r == x,
{
    let mut r: u16 = 0;
    r = #[verifier::truncate] (x as u16);  // ◀ R1
    // ? assert(x == 7 ==> r == 7);
    // ? assert(x == 65536 ==> r == 0);
    r
}

// R2 · `assert(F) by (bit_vector) requires A;` changes the GOAL: F is proved from A ALONE, by the
// bit-vector solver, which knows what a truncating cast, `&` and `>>` do bit by bit. Nothing
// else reaches it, not even the line that defined r: restate that definition in `requires`.
// Afterwards F is known to the ordinary solver for the lines below.
fn r2_mask(x: u32) -> (r: u16)
    ensures
        r == x & 0xFFFF,
{
    let r = #[verifier::truncate] (x as u16);
    // ? assert(r == x & 0xFFFF);
    // ? assert(r == x & 0xFFFF) by (bit_vector);
    assert(r == x & 0xFFFF) by (bit_vector) requires r == #[verifier::truncate] (x as u16);  // ◀ R2
    r
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 with arithmetic in the bit-vector fact: x is 65536 times its high half (x >> 16,
// kept as a u32) plus its low half, cut out by a truncating cast. The bit-vector solver proves
// `*` and `+` facts too (E029), and the ordinary solver then reads the fact over int.
fn w1_halves(x: u32) -> (lo: u16)
    ensures
        x == 65536 * (x >> 16) + lo,
{
    let lo = #[verifier::truncate] (x as u16);
    assert(x == 65536 * (x >> 16) + lo) by (bit_vector) requires lo == #[verifier::truncate] (x as u16);  // ◀ W1
    lo
}

} // verus!
