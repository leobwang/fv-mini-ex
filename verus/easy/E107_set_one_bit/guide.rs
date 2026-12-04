/* Guide for E107 (Set one bit).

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
  - From a terminal: `tools/check-file verus/easy/E107_set_one_bit/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E107` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (u32 words instead of u64;
clearing and toggling a bit instead of setting it).
Assumed: Verus basics (fn, requires/ensures, let, u32/u64, spec fn), and E029's
`assert(F) by (bit_vector);`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// on(x, k): bit k of the u32 word x is 1, where bit 0 is the least significant. The mask
// 1u32 << k has a 1 at bit k only; x & !(1u32 << k) clears bit k of x, x ^ (1u32 << k) flips it.
pub open spec fn on(x: u32, k: u32) -> bool {
    (x >> k) & 1 == 1
}

// ==== Part R ==================================================================================

// R1 · an exec shift `a << k` (or `a >> k`) adds a GOAL: the shift amount must be below the width,
// here k < 32 for a u32. Rust would panic in debug builds otherwise, so Verus asks for a proof:
// "possible bit shift underflow/overflow". A `requires k < 32` (or an `if k < 32` test) gives it.
fn r1_mask(k: u32) -> u32
    requires
        k < 32,  // ◀ R1
{
    // ? let bad = 1u32 << (k + 1);
    1u32 << k
}

// R2 · `assert(F) by (bit_vector) requires A;` changes the GOAL LIST, then the GOAL: A is first a
// goal at that point, then the bit-vector solver proves F from A ALONE. It does not see the
// function's `requires` or what a `let` computed, so a fact about r needs `requires r == …`.
// It does see the body of a non-recursive spec fn such as `on`: no need to unfold it by hand.
fn r2_clear(x: u32, k: u32) -> (r: u32)
    requires
        k < 32,
    ensures
        !on(r, k),
{
    let r = x & !(1u32 << k);
    // ? assert(!on(r, k));
    // ? assert(!on(r, k)) by (bit_vector);
    assert(!on(r, k)) by (bit_vector) requires r == x & !(1u32 << k);  // ◀ R2
    r
}

// R3 · a `forall` inside F changes the CONTEXT: the bit-vector solver proves the fact for every
// bit position j at once, and afterwards the whole forall is known to the ordinary solver, which
// uses it at each `on(r, j)` it meets. So a per-bit postcondition costs one assert, not 32.
fn r3_others(x: u32, k: u32) -> (r: u32)
    requires
        k < 32,
    ensures
        forall|j: u32| j < 32 && j != k ==> on(r, j) == on(x, j),
{
    let r = x & !(1u32 << k);
    assert(forall|j: u32| j < 32 && j != k ==> on(r, j) == on(x, j)) by (bit_vector) requires r == x & !(1u32 << k);  // ◀ R3
    // ? assert(k != 5 ==> on(r, 5) == on(x, 5));
    r
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: toggle bit k. One bit_vector assert proves both postconditions, the forall
// included. It needs two hypotheses: what r is, and k < 32. Without k < 32 the solver tries
// k >= 32, where the shift gives 0, r == x, and bit k is not flipped.
fn w1_toggle(x: u32, k: u32) -> (r: u32)
    requires
        k < 32,
    ensures
        on(r, k) == !on(x, k),
        forall|j: u32| j < 32 && j != k ==> on(r, j) == on(x, j),
{
    let r = x ^ (1u32 << k);
    assert(on(r, k) == !on(x, k) && forall|j: u32| j < 32 && j != k ==> on(r, j) == on(x, j)) by (bit_vector)
        requires
            r == x ^ (1u32 << k),  // ◀ W1
            k < 32,  // ◀ W1
    ;
    r
}

} // verus!
