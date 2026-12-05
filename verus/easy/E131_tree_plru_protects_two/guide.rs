/* Guide for E131 (Tree-PLRU protects the two most recent ways).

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
  - From a terminal: `tools/check-file verus/easy/E131_tree_plru_protects_two/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E131` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a saturating counter instead
of PLRU bits).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, u8, forall/exists), and E107's
`assert(F) by (bit_vector) requires A;`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A 2-bit saturating counter (one entry of a bimodal branch predictor) held in bits 0..1 of a u8.
// The counter value is c & 3, from 0 (strongly not taken) to 3 (strongly taken). up counts one
// step towards 3 and down one step towards 0, both stopping at the end. taken(c): the entry
// predicts "taken", which is counter value 2 or 3, so bit 1 is set.
pub open spec fn up(c: u8) -> u8 {
    if c & 3 == 3 { c } else { (c + 1) as u8 }
}

pub open spec fn down(c: u8) -> u8 {
    if c & 3 == 0 { c } else { (c - 1) as u8 }
}

pub open spec fn taken(c: u8) -> bool {
    c & 2 == 2
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector);` with F about NESTED calls of spec fns changes the GOAL: the
// bit-vector solver unfolds every non-recursive spec fn in F (here up, twice, and taken), if-else
// branches included, and proves F for every value of c at once, all 256 of them. The ordinary
// solver does not know what `&` computes, so the plain assert fails.
proof fn r1_two_ups(c: u8)
    ensures
        taken(up(up(c))),
{
    // ? assert(taken(up(up(c))));
    assert(taken(up(up(c)))) by (bit_vector);  // ◀ R1
}

// R2 · a goal `exists|x: T| P(x)` is proved only when a WITNESS is in the CONTEXT: the verifier
// does not search for one. Assert P at a concrete value, written with the same terms as the
// exists body (here down(2u8), the term marked #[trigger]): the verifier matches that term
// against the exists. When P is a bit fact, the witness assert itself needs `by (bit_vector)`.
proof fn r2_one_down_flips()
    ensures
        exists|c: u8| taken(c) && !taken(#[trigger] down(c)),
{
    // ? assert(taken(2u8) && !taken(down(2u8)));
    assert(taken(2u8) && !taken(down(2u8))) by (bit_vector);  // ◀ R2
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: two downs from ANY counter value stop predicting "taken" (one bit-vector assert
// for all c), while one down is not always enough (one witness, d = 3).
proof fn w1_two_downs(c: u8)
    ensures
        !taken(down(down(c))),
        exists|d: u8| taken(#[trigger] down(d)),
{
    assert(!taken(down(down(c)))) by (bit_vector);  // ◀ W1
    assert(taken(down(3u8))) by (bit_vector);  // ◀ W1
}

} // verus!
