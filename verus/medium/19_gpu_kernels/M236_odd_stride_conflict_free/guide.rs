/* Guide for M236 (Odd strides are conflict-free).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or an assertion fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/19_gpu_kernels/M236_odd_stride_conflict_free/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M236` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (8 memory channels, not banks).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, int, u32), spec `/` and `%` on int,
`forall` and `exists` with triggers (M229 R3). The problem bans nonlinear_arith, so this guide
does not use it either.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_mul_mod_noop_right};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A memory interleaved over 8 channels: byte address a is served by channel chan(a) = a % 8.
pub open spec fn chan(a: int) -> int {
    a % 8
}

// Eight requests, request i at address p + i * d: one_per_channel(p, d) says no two different
// requests share a channel.
pub open spec fn one_per_channel(p: int, d: int) -> bool {
    forall|i: int, j: int|
        #![trigger chan(p + i * d), chan(p + j * d)]
        0 <= i < 8 && 0 <= j < 8 && i != j ==> chan(p + i * d) != chan(p + j * d)
}

// ==== Part R ==================================================================================

// R1 · `lemma_mul_mod_noop_right(x, y, m);` (0 < m) changes the CONTEXT: afterwards
// x * (y % m) % m == (x * y) % m is known. x * y is a product of two unknowns, which the verifier
// treats as an opaque number, so it cannot reduce y inside it by itself. % of a SUM by a literal
// it does handle: once the product is reduced, adding the same a to both sides needs no step.
proof fn r1_reduce(a: int, x: int, y: int)
    ensures
        chan(x * y) == chan(x * (y % 8)),
{
    // ? assert(chan(x * y) == chan(x * (y % 8)));
    lemma_mul_mod_noop_right(x, y, 8);  // ◀ R1
    // ? assert(chan(a + x * y) == chan(a + x * (y % 8)));
}

// R2 · `assert(F) by (bit_vector) requires A;` adds A to the GOAL LIST and then proves the GOAL F
// with the bit-vector solver: every variable is a fixed-width integer (here u32), and the solver
// checks F for all their values. It sees ONLY A: not the function's requires, not earlier facts.
// Afterwards F is known. Odd squares are 1 mod 8: the SMT solver alone does not see it.
proof fn r2_odd_square(u: u32)
    requires
        u % 2 == 1,
    ensures
        (u * u) % 8 == 1,
{
    // ? assert((u * u) % 8 == 1);
    // ? assert((u * u) % 8 == 1) by (bit_vector);
    assert((u * u) % 8 == 1) by (bit_vector) requires u % 2 == 1;  // ◀ R2
}

// R3 · `let u = x as u32;` (x: int) changes the CONTEXT: when 0 <= x < 2^32 is known, u == x is
// known. The bit-vector solver takes only fixed-width variables, so an int fact goes through such
// names: the bit_vector assert about u is then a fact about x.
proof fn r3_bridge(x: int)
    requires
        0 <= x < 8,
        x % 2 == 1,
    ensures
        (x * x) % 8 == 1,
{
    let u = x as u32;
    // ? assert(u == x);
    // ? assert((x * x) % 8 == 1);
    assert((u * u) % 8 == 1) by (bit_vector) requires u % 2 == 1;  // ◀ R3
}

// R4 · `assert forall|x| P(x) implies Q(x) by { … }` changes the CONTEXT: inside the block x is a
// fresh variable and P(x) is known; the block proves Q(x); afterwards forall|x| P(x) ==> Q(x) is
// known. A lemma call needs a particular x, and outside the block there is none.
proof fn r4_forall(y: int)
    ensures
        forall|x: int| 0 <= x < 8 ==> #[trigger] chan(x * y) == chan(x * (y % 8)),
{
    assert forall|x: int| 0 <= x < 8 implies #[trigger] chan(x * y) == chan(x * (y % 8)) by {
        // ? assert(0 <= x < 8);
        lemma_mul_mod_noop_right(x, y, 8);  // ◀ R4
    }
}

// R5 · a goal `!forall|i, j| … ==> Q(i, j)` (here `!one_per_channel(p, 2)`) is the GOAL "some pair
// breaks Q". The verifier never invents the pair: it tries only values at which the forall's
// trigger terms appear. `assert(…)` about chan at a pair changes the CONTEXT: the terms appear
// there, and the goal is proved. Requests 0 and 4 at stride 2 are 8 bytes apart: same channel.
proof fn r5_refute(p: int)
    ensures
        !one_per_channel(p, 2),
{
    // ? assert(one_per_channel(p, 3));
    assert(chan(p + 0 * 2) == chan(p + 4 * 2));  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R2: for any odd y, however large, chan(y) * y lands on channel 1. Reduce y inside
// the product to chan(y) (R1), name chan(y) as a u32 (R3), and let the bit-vector solver check
// odd squares (R2), with the oddness restated in its requires.
proof fn w1_odd_times_residue(y: int)
    requires
        0 <= y,
        y % 2 == 1,
    ensures
        chan(chan(y) * y) == 1,
{
    lemma_mul_mod_noop_right(chan(y), y, 8);  // ◀ W1
    let u = chan(y) as u32;
    assert((u * u) % 8 == 1) by (bit_vector) requires u % 2 == 1;  // ◀ W1
}

} // verus!
