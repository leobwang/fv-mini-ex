/* Guide for E135 (Spend a send credit).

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
  - From a terminal: `tools/check-file verus/easy/E135_spend_a_credit/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E135` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no credits, no queue pairs).
Assumed: Verus basics (fn, requires/ensures, structs and impl, u32, if/return, bool, spec code
on int).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A parking Lot: free is the number of empty spaces, size the number of spaces in all.
struct Lot {
    free: u32,
    size: u32,
}

// ==== Part R ==================================================================================

impl Lot {
    // R1 · `&mut self` and a field assignment `self.free = e;` change the CONTEXT: afterwards
    // self.free == e, and every other field keeps its value. In the ensures, old(self) is self at
    // the call and final(self) is self at the return; in the body, old(self) is still the value
    // at the call.
    fn r1_leave(&mut self)
        requires
            old(self).free < old(self).size,
        ensures
            final(self).free == old(self).free + 1,
            final(self).size == old(self).size,
    {
        self.free = self.free + 1;  // ◀ R1
        // ? assert(self.size == old(self).size);
    }

    // R2 · `ensures yes == (P)` on a bool result changes the GOAL LIST: at every return, the value
    // returned must equal P, in both directions. So `true` may be returned only where P holds, and
    // `false` only where P fails: a function that always says no does not pass.
    fn r2_has_two(&self) -> (yes: bool)
        ensures
            yes == (self.free >= 2),
    {
        // ? return false;
        if self.free >= 2 {
            return true;  // ◀ R2
        }
        false
    }

    // R3 · exec `a - b` on an unsigned type adds an UNDERFLOW goal to the GOAL LIST: 0 <= a - b.
    // An early return on the bad case (`if self.free == 0 { return; }`) changes the CONTEXT for
    // the code after it: there self.free != 0 is known, so self.free - 1 stays in range.
    fn r3_park(&mut self)
        ensures
            final(self).free <= old(self).free,
    {
        if self.free == 0 {
            return;  // ◀ R3
        }
        self.free = self.free - 1;
    }
}

// ==== Part W ==================================================================================

impl Lot {
    // W1 · R1 + R2 + R3: a bus takes two spaces, so it parks only if two are free. The second
    // ensures describes free at the return with a spec `if`: one value when parked, another when
    // not. Its `else` value is cast `as int` because the `then` value (a subtraction in spec code)
    // is an int.
    fn w1_park_bus(&mut self) -> (parked: bool)
        ensures
            parked == (old(self).free >= 2),
            final(self).free == if parked { old(self).free - 2 } else { old(self).free as int },
    {
        if self.free < 2 {
            // ? return true;
            return false;  // ◀ W1
        }
        self.free = self.free - 2;  // ◀ W1
        true
    }
}

} // verus!
