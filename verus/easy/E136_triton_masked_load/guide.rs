/* Guide for E136 (Masked load with a fill value).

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
  - From a terminal: `tools/check-file verus/easy/E136_triton_masked_load/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E136` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a table of u8
entries whose first k entries are filled, and a u32 value with a soft and a hard cap).
Assumed: Verus basics (fn, requires/ensures, if/else, u8/u32/usize, Vec and v@, `as int`).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A table v: &Vec<u8> whose first k entries are filled (k <= v.len()); entries k.. are spare
// capacity. A value x: u32 with a soft cap and a hard cap, soft <= hard.

// ==== Part R ==================================================================================

// R1 · reading `v[i]` in exec code adds the goal i < v.len() to the GOAL LIST (a precondition of
// the Vec index). Any known facts that imply it are enough: from i < k and k <= v.len() the
// verifier gets i < v.len() by itself (linear arithmetic). Afterwards the value read is v@[i].
fn r1_read_filled(v: &Vec<u8>, i: usize, k: usize) -> (r: u8)
    requires
        i < k,
        k <= v.len(),  // ◀ R1
    ensures
        r == v[i as int],
{
    // ? assert(i < v.len());
    v[i]
}

// R2 · `if c { … } else { … }` changes the CONTEXT: c is known in the then branch and !c in the
// else branch, with everything that follows from them (v.len() > 0 from i < v.len()). So a test
// written in the code can be the fact a goal in its branch needs: here i < v.len() for the read.
// In the else branch that fact is missing, and the same read fails.
fn r2_read_if_inside(v: &Vec<u8>, i: usize) -> (r: u8) {
    if i < v.len() {
        // ? assert(v.len() > 0);
        v[i]
    } else {
        // ? assert(i >= v.len());
        // ? let bad: u8 = v[i];
        0
    }
}

// R3 · `ensures r == if c { A } else { B }` puts one goal in the GOAL LIST at every return: the
// returned value equals A when c holds and B when it does not. A return in a branch is checked
// with that branch's condition known (R2), so the code's test must match c exactly: a looser test
// (the hard cap for the soft cap) returns A in cases where the ensures asks for B.
fn r3_soft_cap(x: u32, soft: u32, hard: u32) -> (r: u32)
    requires
        soft <= hard,
    ensures
        r == if x <= soft { x } else { soft },
{
    // ? return if x <= hard { x } else { soft };
    if x <= soft {
        return x;  // ◀ R3
    }
    soft
}

} // verus!
