/* Guide for E123 (Constant-time select).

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
  - From a terminal: `tools/check-file verus/easy/E123_ct_select_mask/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E123` runs every experiment and prints what it says.
  - This guide obeys the exercise's BANNED line too: no branches anywhere, not even in a spec, so
    every postcondition is written as one implication per mask value.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (u32 words instead of u64, and
another branch-free formula).
Assumed: Verus basics (fn, requires/ensures, let, u32/u64), and E029/E107's
`assert(F) by (bit_vector);`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A mask m: u32 is all zeros (0) or all ones (u32::MAX, 32 one bits). `x & m` keeps the bits of x
// where m has a 1, `x | m` sets them, and `!m` is bitwise NOT (C's `~m`): it flips all 32 bits.

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector);` on a mask identity changes the CONTEXT. The ordinary solver
// does not know what `&`, `|` or `!` compute, not even `x & u32::MAX == x`. The bit-vector solver
// proves it, and afterwards the ordinary solver knows it. State F about the expression itself:
// the bit-vector solver does not see the `let`, so for it `r` is any u32. The ordinary solver
// does see it, so the fact carries over to `r` with no `requires r == …`.
fn r1_keep(x: u32) -> (r: u32)
    ensures
        r == x,
{
    let r = x & u32::MAX;
    // ? assert(r == x);
    // ? assert(r == x) by (bit_vector);
    assert((x & u32::MAX) == x) by (bit_vector);  // ◀ R1
    r
}

// R2 · one implication per mask value, `m == K ==> F`, changes the CONTEXT. A mask that is a
// variable can be 0 or u32::MAX, and `x & m` is a different value in each case, so no single
// equation holds for both. The bit-vector solver proves each implication for every m; afterwards
// the ordinary solver applies it wherever m == K is known.
fn r2_gate(m: u32, x: u32) -> (r: u32)
    ensures
        m == u32::MAX ==> r == x,
        m == 0 ==> r == 0,
{
    let r = x & m;
    // ? assert((x & m) == x) by (bit_vector);
    assert(m == u32::MAX ==> (x & m) == x) by (bit_vector);  // ◀ R2
    assert(m == 0 ==> (x & m) == 0) by (bit_vector);  // ◀ R2
    r
}

// R3 · `!m` flips every bit, so it turns the all-ones mask into 0 and 0 into all ones: `x & !m`
// keeps x exactly where `x & m` drops it. This too is unknown to the ordinary solver, even for
// the constant `!0u32`, and changes the CONTEXT only through a bit-vector assert.
fn r3_complement(m: u32, x: u32) -> (r: u32)
    ensures
        m == 0 ==> r == x,
        m == u32::MAX ==> r == 0,
{
    let r = x & !m;
    // ? assert(!0u32 == u32::MAX);
    assert(m == 0 ==> (x & !m) == x) by (bit_vector);  // ◀ R3
    assert(m == u32::MAX ==> (x & !m) == 0) by (bit_vector);  // ◀ R3
    r
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: another branch-free select, (a | !m) & (b | m). With m all ones it is
// (a | 0) & (b | all ones) == a; with m == 0 it is (a | all ones) & (b | 0) == b. One bit-vector
// assert per mask value, each about the expression `r` was bound to.
fn w1_select_or_and(m: u32, a: u32, b: u32) -> (r: u32)
    ensures
        m == u32::MAX ==> r == a,
        m == 0 ==> r == b,
{
    let r = (a | !m) & (b | m);
    assert(m == u32::MAX ==> ((a | !m) & (b | m)) == a) by (bit_vector);  // ◀ W1
    assert(m == 0 ==> ((a | !m) & (b | m)) == b) by (bit_vector);  // ◀ W1
    r
}

} // verus!
