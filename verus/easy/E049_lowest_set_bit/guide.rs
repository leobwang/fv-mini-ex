/* Guide for E049 (Lowest set bit).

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
  - From a terminal: `tools/check-file verus/easy/E049_lowest_set_bit/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E049` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (u32 instead of u64, the highest
1 bit instead of the lowest).
Assumed: Verus basics (fn, requires/ensures, u32/u64, spec fn, assert), E029 (`by (bit_vector)`).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// bit_at(x, k) = bit k of the u32 x, counting from 0 at the least significant end: 0 or 1.
pub open spec fn bit_at(x: u32, k: u32) -> u32 {
    (x >> k) & 1
}

// ==== Part R ==================================================================================

// R1 · the vstd spec of `x.trailing_zeros()` changes the CONTEXT. After `r = x.trailing_zeros();`
// the verifier knows, for every unsigned width W (8, 16, 32, 64): r <= W; r == W exactly when
// x == 0; when r < W, bit r of x is 1; and every bit below r is 0. The last fact is the
// minimality: r is the LOWEST 1 bit. These facts come from vstd's axiom_u32_trailing_zeros
// (axiom_u64_trailing_zeros for u64), which is always on. They speak about `>>` and `&` only:
// nothing links them to `%` or `/` without a `by (bit_vector)` assert (E029).
// (`r` starts at 0 so that the function still compiles with the step commented out.)
fn r1_trailing_zeros(x: u32) -> (r: u32)
    ensures
        x != 0 ==> r < 32,
        x != 0 ==> bit_at(x, r) == 1,
        x == 0 ==> r == 32,
{
    let mut r: u32 = 0;
    r = x.trailing_zeros();  // ◀ R1
    // ? assert(forall|k: u32| k < r ==> #[trigger] bit_at(x, k) == 0);
    // ? assert(r < 32);
    // ? assert(r == 0 <==> x % 2 == 1);
    r
}

// ==== Part W ==================================================================================

// W1 · R1's sibling `x.leading_zeros()` + a bit_vector assert: the HIGHEST 1 bit of a nonzero x
// is at 31 - x.leading_zeros(). The spec of leading_zeros has the same shape as R1's (at most
// 32, 32 only for x == 0, the bits above the answer are 0), but it states the answer's bit as
// `!= 0`, not `== 1`. One bit_vector assert turns one into the other.
fn w1_highest_bit(x: u32) -> (r: u32)
    requires
        x != 0,
    ensures
        r < 32,
        bit_at(x, r) == 1,
        forall|k: u32| r < k < 32 ==> #[trigger] bit_at(x, k) == 0,
{
    let mut r: u32 = 0;
    r = 31 - x.leading_zeros();  // ◀ W1
    // ? assert(bit_at(x, r) != 0);
    // ? assert(bit_at(x, r) == 1);
    assert((x >> r) & 1 != 0 ==> (x >> r) & 1 == 1) by (bit_vector);  // ◀ W1
    r
}

} // verus!
