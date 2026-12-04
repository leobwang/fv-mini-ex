/* Guide for E089 (Use a type invariant).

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
  - From a terminal: `tools/check-file verus/easy/E089_percent_type_invariant/guide.rs` verifies
    the file as it stands; `tools/guide_sync.py -v verus E089` runs every experiment and prints
    what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a Battery, no
percentages). The exercise uses each entry once, so there is no Part W.
Assumed: E064 (#[verifier::type_invariant], use_type_invariant on a &self and on a by-value self,
struct literals checked against inv) and E088 (impl View, self@).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Battery holds `charge` units and has room for `cap`: it is never overcharged, charge <= cap.
// Its view is the pair (charge, cap). The type invariant inv states charge <= cap.
pub struct Battery {
    charge: u16,
    cap: u16,
}

impl View for Battery {
    type V = (nat, nat);

    closed spec fn view(&self) -> (nat, nat) {
        (self.charge as nat, self.cap as nat)
    }
}

impl Battery {
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        self.charge <= self.cap
    }

    // ==== Part R ==============================================================================

    // R1 · `proof { use_type_invariant(self); }` in a `&self` method changes the CONTEXT: inv of
    // the Battery you are handed is NOT known by itself, even though every Battery satisfies it.
    // The call makes self.inv() known from that line on, and with it charge <= cap, so the u16
    // subtraction cap - charge cannot go below 0.
    pub fn r1_room(&self) -> (r: u16)
        ensures
            r == self@.1 - self@.0,
    {
        // ? assert(self.charge <= self.cap);
        proof { use_type_invariant(self); }  // ◀ R1
        // ? assert(self@.0 <= self@.1);
        self.cap - self.charge
    }

    // R2 · `proof { use_type_invariant(&*self); }` in a `&mut self` method changes the CONTEXT the
    // same way. Here self is a `&mut Battery`, and use_type_invariant wants a shared reference to
    // the value: `&*self` reborrows it. Passing `self` itself is refused before verification.
    // Ask before the first assignment, while self is still the value you were handed.
    pub fn r2_top_up(&mut self) -> (added: u16)
        ensures
            final(self)@ == (old(self)@.1, old(self)@.1),
            added == old(self)@.1 - old(self)@.0,
    {
        // ? proof { use_type_invariant(self); }
        proof { use_type_invariant(&*self); }  // ◀ R2
        let added = self.cap - self.charge;
        self.charge = self.cap;
        added
    }

    // R3 · a field assignment `self.f = e` adds a GOAL right after it: inv for the new value of
    // self. A write that keeps charge <= cap passes on its own; one that may break it fails with
    // "value may fail to meet its declared type invariant after assignment". So inv holds again
    // after every assignment, which is why R1 and R2 may assume it.
    pub fn r3_drain(&mut self)
        ensures
            final(self)@.0 == 0,
    {
        // ? self.cap = 0;
        // ? self.charge = self.cap;
        self.charge = 0;
    }
}

} // verus!
