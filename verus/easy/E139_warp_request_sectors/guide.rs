/* Guide for E139 (A misaligned warp request touches a fifth sector).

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
  - From a terminal: `tools/check-file verus/easy/E139_warp_request_sectors/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E139` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (thread blocks of
128 threads, not memory sectors).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, assert, int arithmetic), and what
`exists|x: int| P(x)` means.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A 1D launch with blocks of 128 threads: global thread index t runs in block block_of(t).
// Division by a literal, so the verifier knows t == 128 * block_of(t) + t % 128 and
// 0 <= t % 128 < 128 by itself.
pub open spec fn block_of(t: int) -> int {
    t / 128
}

// ==== Part R ==================================================================================

// R1 · asserting a fact about a witness changes the CONTEXT, and that proves an `exists` GOAL.
// The verifier never searches for a witness. It proves `exists|t| P(t)` only when a term that
// matches the quantifier's trigger (here block_of(t)) already appears at some w with P(w) known.
// `assert(P(w));` both proves P(w) and puts the term there. Block b's first thread is 128 * b.
proof fn r1_witness(b: int)
    requires
        0 <= b,
    ensures
        exists|t: int| 0 <= t && #[trigger] block_of(t) == b,
{
    // ? assert(block_of(128 * b + 127) == b);
    // ? assert(block_of(128 * b + 128) == b);
    assert(block_of(128 * b) == b);  // ◀ R1
}

// R2 · `if c { … } else { … }` in a proof changes the CONTEXT of each branch: c is known in the
// first and !c in the second, and the GOAL must be proved at the end of each. When no single
// witness works for every input, split, and give each branch its own. Here: of two neighbouring
// blocks b and b + 1, one has an even index, but which one depends on b.
proof fn r2_cases(b: int)
    requires
        0 <= b,
    ensures
        exists|t: int| 128 * b <= t < 128 * b + 256 && #[trigger] block_of(t) % 2 == 0,
{
    // ? assert(block_of(128 * b) % 2 == 0);
    if b % 2 == 0 {
        assert(block_of(128 * b) % 2 == 0);  // ◀ R2
    } else {
        assert(block_of(128 * b + 128) % 2 == 0);  // ◀ R2
    }
}

// R3 · calling a lemma `l(args);` changes the GOAL LIST and the CONTEXT: l's requires at args
// become goals at the call, and l's ensures at args are known after it. A proved lemma is reused
// this way, with the arguments chosen so that its ensures is the fact needed.
proof fn r3_call(t: int)
    requires
        0 <= t,
    ensures
        exists|u: int| 0 <= u && #[trigger] block_of(u) == block_of(t) + 1,
{
    // ? r1_witness(block_of(t) - 1);
    r1_witness(block_of(t) + 1);  // ◀ R3
}

} // verus!
