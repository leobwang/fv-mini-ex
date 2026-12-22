/* Guide for E148 (xorshift32: exec step equals the spec).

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
  - From a terminal: `tools/check-file verus/easy/E148_xorshift32_step/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E148` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (Gray codes instead of a PRNG).
Assumed: Verus basics (fn, spec fn, proof fn, requires/ensures, let mut, u32/nat), a lemma that
calls itself, and E029/E106's `assert(F) by (bit_vector);`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// gray(x) is the Gray code of x: each bit XORed with the bit above it. The top bit (bit 31) has
// none above it, so it stays. A u32 has its top bit set exactly when it is >= 0x8000_0000 (2^31).
spec fn gray(x: u32) -> u32 {
    x ^ (x >> 1)
}

// gray applied k times
spec fn gray_iter(x: u32, k: nat) -> u32
    decreases k,
{
    if k == 0 { x } else { gray(gray_iter(x, (k - 1) as nat)) }
}

// x halved k times, rounding down each time
spec fn halve(x: nat, k: nat) -> nat
    decreases k,
{
    if k == 0 { x } else { halve(x, (k - 1) as nat) / 2 }
}

// ==== Part R ==================================================================================

// R1 · exec `^`, `<<`, `>>` change the CONTEXT: on machine integers they mean the same as in spec
// code, so after `s = s ^ (s >> 1)` the verifier knows s == gray(x), by matching the two
// expressions. It does not know which number that is: outside by (bit_vector) it never computes
// `^` or a shift.
fn r1_gray(x: u32) -> (s: u32)
    ensures
        s == gray(x),
{
    let mut s = x;
    s = s ^ (s >> 1);  // ◀ R1
    // ? assert(gray(4) == 6);
    // ? assert(gray(4) == 6) by (bit_vector);
    s
}

// R2 · `assert(F) by (bit_vector) requires A;` changes the CONTEXT: afterwards F is known. The
// bit-vector solver unfolds the non-recursive spec fn gray by itself and checks every x at once.
// It sees nothing but F and A: a `requires` of the lemma that it needs is repeated as A.
proof fn r2_top_bit(x: u32)
    requires
        x >= 0x8000_0000,
    ensures
        gray(x) >= 0x8000_0000,
{
    // ? assert(gray(x) >= 0x8000_0000);
    // ? assert(gray(x) >= 0x8000_0000) by (bit_vector);
    assert(gray(x) >= 0x8000_0000) by (bit_vector) requires x >= 0x8000_0000;  // ◀ R2
}

// R3 · a call of the lemma itself for k - 1 changes the CONTEXT: its ensures is known for k - 1
// (the induction hypothesis). The verifier unfolds halve(x, k) one step by itself, down to
// halve(x, k - 1), and stops there: what holds for k - 1 has to come from the call.
proof fn r3_halve(x: nat, k: nat)
    ensures
        halve(x, k) <= x,
    decreases k,
{
    if k > 0 {
        // ? assert(halve(x, k) == halve(x, (k - 1) as nat) / 2);
        // ? assert(halve(x, (k - 1) as nat) <= x);
        r3_halve(x, (k - 1) as nat);  // ◀ R3
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: the top bit survives any number of Gray steps. The recursive call gives the fact
// for the state before the last step, and r2_top_bit carries it over that step.
proof fn w1_top_bit_iter(x: u32, k: nat)
    requires
        x >= 0x8000_0000,
    ensures
        gray_iter(x, k) >= 0x8000_0000,
    decreases k,
{
    if k > 0 {
        w1_top_bit_iter(x, (k - 1) as nat);  // ◀ W1
        // ? assert(gray_iter(x, k) >= 0x8000_0000);
        r2_top_bit(gray_iter(x, (k - 1) as nat));  // ◀ W1
    }
}

} // verus!
