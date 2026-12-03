/* Guide for E051 (Shift is division).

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
  - From a terminal: `tools/check-file verus/easy/E051_shift_is_division/guide.rs` verifies the file
    as it stands; `tools/guide_sync.py -v verus E051` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no KiB, no variable shift).
Assumed: Verus basics (fn, proof fn, requires/ensures, assert, proof { } blocks in exec code),
u64 and the spec types nat/int, `x as nat`.
*/
use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma2_to64};
use vstd::bits::lemma_u64_shr_is_div;

verus! {

// ==== Part R ==================================================================================

// R1 · `lemma_u64_shr_is_div(x, s);` changes the CONTEXT: afterwards `x >> s == x as nat /
// pow2(s as nat)` is known. Its `requires s < 64` becomes a GOAL at the call. By itself the
// verifier knows nothing about what `>>` computes. The lemma is a proof fn, so exec code calls it
// inside `proof { ... }`. pow2(5) stays symbolic: the lemma says nothing about its value.
fn r1_shr(y: u64) -> (r: u64)
    ensures
        r == y as nat / pow2(5),
{
    // ? assert(y >> 5 == y as nat / pow2(5));
    proof {
        lemma_u64_shr_is_div(y, 5);  // ◀ R1
        // ? lemma_u64_shr_is_div(y, 64);
    }
    y >> 5
}

// R2 · `lemma2_to64();` changes the CONTEXT: the values pow2(0) == 1, pow2(1) == 2, ...,
// pow2(32) == 0x1_0000_0000, and pow2(64), become known. vstd defines pow2 through an opaque
// `pow`, so the verifier never unfolds it: without the lemma even pow2(1) == 2 is unknown.
// Exponents 33 to 63 are not in this lemma.
proof fn r2_values()
    ensures
        pow2(5) == 32,
        pow2(32) == 0x1_0000_0000,
{
    // ? assert(pow2(1) == 2);
    lemma2_to64();  // ◀ R2
    // ? assert(pow2(40) == 0x100_0000_0000);
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: a byte count to 512-byte disk sectors, by a shift. R1 turns `bytes >> 9` into
// bytes / pow2(9); R2 supplies pow2(9) == 512.
fn w1_sectors(bytes: u64) -> (n: u64)
    ensures
        n == bytes / 512,
{
    proof {
        lemma_u64_shr_is_div(bytes, 9);  // ◀ W1
        lemma2_to64();  // ◀ W1
    }
    bytes >> 9
}

} // verus!
