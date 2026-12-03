/* Guide for E064 (Struct with a type invariant).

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
  - From a terminal: `tools/check-file verus/easy/E064_struct_with_a_type_invariant/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus E064` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Interval, no bounds).
Assumed: Verus basics (fn, requires/ensures, structs, u32/u64 and overflow checks, spec fn,
proof { } blocks), and Rust modules (`mod m { pub ... }`, private fields).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Tank holds `level` units of water and has room for `cap`: it is never overfull, level <= cap.
// The fields are private to `mod tank`, so code outside the module cannot read or build a Tank
// except through the module's pub fns.
mod tank {
    use vstd::prelude::*;

    pub struct Tank {
        level: u32,
        cap: u32,
    }

    impl Tank {
        // The type invariant: every Tank that exec code can hold satisfies it.
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            self.level <= self.cap
        }

        // The observers. `closed`: their bodies are visible inside `mod tank` only (R2).
        pub closed spec fn level(self) -> int {
            self.level as int
        }

        pub closed spec fn cap(self) -> int {
            self.cap as int
        }

        // ==== Part R ==============================================================================

        // R1 · `#[verifier::type_invariant]` on a spec fn inv, then
        // `proof { use_type_invariant(self); }` changes the CONTEXT: for a Tank you are handed
        // (here `&self`), inv is NOT known by itself, even though every Tank satisfies it. The
        // call makes self.inv() known from that line on, and with it level <= cap, so the u32
        // subtraction cap - level cannot go below 0.
        pub fn r1_fits(&self, want: u32) -> (r: bool)
            ensures
                r == (self.level() + want <= self.cap()),
        {
            // ? assert(self.level <= self.cap);
            proof { use_type_invariant(self); }  // ◀ R1
            // ? assert(self.inv());
            want <= self.cap - self.level
        }

        // R2 · `pub closed spec fn` observers over private fields change the CONTEXT by place:
        // inside the module (here) the body of level() is known, so level() is just the field and
        // a spec about level() is a spec about self.level. Outside the module (r2_outside, below
        // the module) the body is hidden: only `ensures` clauses of pub fns say anything there.
        pub fn r2_level(&self) -> (r: u32)
            ensures
                r == self.level(),
        {
            // ? assert(self.level() == self.level as int);
            self.level
        }

        // R3 · a struct literal `Tank { level: l, cap: c }` adds a GOAL: inv for the new value,
        // l <= c. That is why R1 may assume inv: no Tank is ever built without proving it. Verus
        // reports a failure as "constructed value may fail to meet its declared type invariant".
        pub fn r3_empty(cap: u32) -> (t: Tank)
            ensures
                t.level() == 0,
                t.cap() == cap,
        {
            // ? let bad = Tank { level: 1, cap: 0 };
            // ? let full = Tank { level: cap, cap };
            Tank { level: 0, cap }
        }

        // R4 · `use_type_invariant(&self)` for a method that takes `self` BY VALUE: the call wants a
        // reference. Passing `self` itself moves it into the proof block, and Rust then refuses
        // every later use of self.
        pub fn r4_into_room(self) -> (r: u32)
            ensures
                r == self.cap() - self.level(),
        {
            // ? proof { use_type_invariant(self); }
            proof { use_type_invariant(&self); }  // ◀ R4
            self.cap - self.level
        }

        // ==== Part W ==============================================================================

        // W1 · R3 + R4: a by-value method that builds a new Tank. The literal's inv,
        // level - d <= cap, needs the old inv, so ask for it before building. The probe is the
        // same literal before the use_type_invariant line: there it fails. (Commenting out the
        // use_type_invariant line gives the same error on the last literal.)
        pub fn w1_drain(self, d: u32) -> (t: Tank)
            requires
                d <= self.level(),
            ensures
                t.level() == self.level() - d,
                t.cap() == self.cap(),
        {
            // ? let early = Tank { level: self.level - d, cap: self.cap };
            proof { use_type_invariant(&self); }
            Tank { level: self.level - d, cap: self.cap }
        }
    }
}

// R2 (continued) · outside `mod tank` the observers are opaque: their bodies, and inv, are
// hidden. use_type_invariant is refused here, since inv itself is not visible.
fn r2_outside(t: &tank::Tank) -> (r: u32)
    ensures
        r == t.level(),
{
    // ? assert(t.level() >= 0);
    // ? assert(t.level() <= t.cap());
    // ? proof { use_type_invariant(t); }
    t.r2_level()
}

} // verus!
