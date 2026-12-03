/* Guide for E057 (Swap two Vecs).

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
  - From a terminal: `tools/check-file verus/easy/E057_swap_two_vecs/guide.rs` verifies the file as
    it stands; `tools/guide_sync.py -v verus E057` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Vec<u64>, no lengths).
Assumed: Verus basics (fn, ensures, if, Vec and its view v@), and E024 (&mut parameters, old(x)
and final(x) in ensures).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A double buffer: `front` is the frame on screen, `back` the frame being drawn. When the drawing
// is done the two are exchanged ("flip"), and neither frame is copied.

// ==== Part R ==================================================================================

// R1 · `std::mem::swap(x, y);` changes the CONTEXT: afterwards x holds what y held and y holds
// what x held (x@ == old(y)@ and y@ == old(x)@). It works for any type, Copy or not: it moves the
// two values (for a Vec: pointer, length, capacity), so no element is copied. `core::mem::swap`
// is the same function.
fn r1_flip(front: &mut Vec<u8>, back: &mut Vec<u8>)
    ensures
        final(front)@ == old(back)@,
        final(back)@ == old(front)@,
{
    // ? assert(front@ =~= old(back)@);
    std::mem::swap(front, back);  // ◀ R1
    // ? assert(back@ == old(front)@);
}

// ==== Part W ==================================================================================

// W1 · R1 under an `if`: put the smaller of two u64 cells first. Only one branch swaps; on the
// other path nothing changed, so "both unchanged" holds by itself and no `else` is needed.
fn w1_order(lo: &mut u64, hi: &mut u64)
    ensures
        *final(lo) <= *final(hi),
        (*final(lo) == *old(lo) && *final(hi) == *old(hi)) || (*final(lo) == *old(hi) && *final(hi) == *old(lo)),
{
    if *lo > *hi {
        core::mem::swap(lo, hi);  // ◀ W1
    }
}

} // verus!
