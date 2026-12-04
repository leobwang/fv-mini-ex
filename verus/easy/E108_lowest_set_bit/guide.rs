/* Guide for E108 (Lowest set bit).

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
  - From a terminal: `tools/check-file verus/easy/E108_lowest_set_bit/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E108` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (u32 words, | and ^, no masks
of interrupt lines).
Assumed: Verus basics (fn, requires/ensures, u32/u64, spec fn, proof fn, assert, forall with
#[trigger]), x.trailing_zeros() on a nonzero x (E049), by (bit_vector) on a closed fact (E029).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// bit32(x, i) says bit i of the u32 x is 1, counting from 0 at the least significant end. It is
// the u32 version of the exercise's bit.
pub open spec fn bit32(x: u32, i: u32) -> bool {
    (x >> i) & 1 == 1
}

// ==== Part R ==================================================================================

// R1 · `w.trailing_zeros()` on a computed word w changes the CONTEXT, but only about w. After
// `r = (a | b).trailing_zeros();` the verifier knows: r <= 32, r == 32 exactly when a | b == 0,
// bit r of a | b is 1 when r < 32, and every bit of a | b below r is 0. It knows nothing about
// the bits of a or of b: outside `by (bit_vector)`, `|`, `&`, `>>` have no meaning to it.
// (`r` starts at 0 so that the function still compiles with the step commented out.)
fn r1_tz_of_word(a: u32, b: u32) -> (r: u32)
    requires
        a | b != 0,
    ensures
        r < 32,
        bit32(a | b, r),
        forall|j: u32| j < r ==> !bit32(a | b, j),
{
    let mut r: u32 = 0;
    r = (a | b).trailing_zeros();  // ◀ R1
    // ? assert(r < 32);
    // ? assert(bit32(a, r) || bit32(b, r));
    r
}

// R2 · `assert(F) by (bit_vector) requires A;` changes the GOAL LIST, then the CONTEXT. Each `A`
// is first a goal where the assert stands. Then the bit-vector solver proves F from `A` ALONE:
// the function's `requires` and the lines above (here `let m = a | b;`) are invisible to it, so
// a local name such as m is an arbitrary u32 unless `A` says what it is. Afterwards F is known.
// F may use an open spec fn such as bit32: the solver unfolds its body.
fn r2_named_word(a: u32, b: u32, i: u32) -> (m: u32)
    ensures
        bit32(m, i) == (bit32(a, i) || bit32(b, i)),
{
    let m = a | b;
    // ? assert(bit32(m, i) == (bit32(a, i) || bit32(b, i))) by (bit_vector);
    assert(bit32(m, i) == (bit32(a, i) || bit32(b, i))) by (bit_vector) requires m == a | b;  // ◀ R2
    m
}

// R3 · a `forall` inside `by (bit_vector)` changes the CONTEXT: the per-bit fact becomes known for
// every index j at once. Like any forall, it is used only at an index j where its #[trigger] term
// appears. Put the trigger on the term the GOAL mentions (here bit32(a, j)): the instance at the
// goal's j then names bit32(a | b, j), which is the trigger of the `requires` forall, and the two
// facts together close the goal.
proof fn r3_every_bit(a: u32, b: u32, n: u32)
    requires
        forall|j: u32| j < n ==> !bit32(a | b, j),
    ensures
        forall|j: u32| j < n ==> !bit32(a, j),
{
    // ? assert(forall|j: u32| j < n ==> !bit32(a, j));
    assert(forall|j: u32| bit32(a | b, j) == (#[trigger] bit32(a, j) || bit32(b, j))) by (bit_vector);  // ◀ R3
}

// ==== Part W ==================================================================================

// W1 · R2 + R1 + R2 + R3: the lowest bit where two different words a and b differ, the lowest
// set bit of d = a ^ b. A bit_vector assert first shows d != 0 (R2; a != b alone says nothing
// about ^). Then trailing_zeros on d (R1), and one forall bit_vector assert carries d's facts
// back to a and b (R2's requires naming d, R3's trigger on a term of the goal).
fn w1_first_difference(a: u32, b: u32) -> (r: u32)
    requires
        a != b,
    ensures
        r < 32,
        bit32(a, r) != bit32(b, r),
        forall|j: u32| j < r ==> bit32(a, j) == bit32(b, j),
{
    let d = a ^ b;
    assert(d != 0) by (bit_vector) requires d == a ^ b, a != b;  // ◀ W1
    let r = d.trailing_zeros();
    assert(forall|j: u32| bit32(d, j) == (#[trigger] bit32(a, j) != bit32(b, j))) by (bit_vector) requires d == a ^ b;  // ◀ W1
    r
}

} // verus!
