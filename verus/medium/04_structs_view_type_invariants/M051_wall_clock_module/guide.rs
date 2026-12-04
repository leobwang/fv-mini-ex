/* Guide for M051 (Wall clock behind a module).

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
  - From a terminal: `tools/check-file verus/medium/04_structs_view_type_invariants/M051_wall_clock_module/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M051` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no clock, no hours or minutes).
Assumed: Verus basics (fn, requires/ensures, structs, u8/u16 and overflow checks, spec fn,
proof { } blocks, &mut self with old/final), and Rust modules (`mod m { pub ... }`, private
fields).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Length is `ft` feet and `inch` inches, in private fields of `mod ruler`. Its view is the
// length in inches, 12 * ft + inch. Code outside the module can neither read the fields nor build
// a Length except through the module's pub fns.
mod ruler {
    use vstd::prelude::*;

    pub struct Length {
        ft: u16,
        inch: u8,
    }

    impl View for Length {
        type V = int;

        closed spec fn view(&self) -> int {
            12 * self.ft + self.inch
        }
    }

    impl Length {
        // ==== Part R ==============================================================================

        // R1 · the body of a `#[verifier::type_invariant]` spec fn is yours to choose, one `&&&`
        // line per conjunct, and it changes the CONTEXT of every method that asks for it (R2) and
        // the GOAL LIST of every place that builds or changes a value (R5). Too weak: a method that
        // needs a bound fails. Too strong: building a value fails. `inch < 12` makes the inch count
        // canonical; `ft < 5000` keeps 12 * ft + inch below 60000, inside u16.
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            &&& self.inch < 12  // ◀ R1
            &&& self.ft < 5000  // ◀ R1
            // ? &&& false
        }

        // R2 · `proof { use_type_invariant(self); }` in a `&self` method changes the CONTEXT: from
        // that line on, inv of self is known. Before it nothing bounds the fields, although every
        // Length satisfies inv. Inside the module the closed view's body is known, so `self@` is
        // 12 * self.ft + self.inch here. Compute in the wider type: `self.inch as u16`.
        pub fn r2_total(&self) -> (r: u16)
            ensures
                r == self@,
                r < 60000,
        {
            // ? assert(self.inch < 12);
            proof { use_type_invariant(self); }  // ◀ R2
            // ? let bad: u8 = 30 * self.inch;
            12 * self.ft + self.inch as u16
        }

        // R3 (in the module) · a pub fn's `ensures` is all that a client outside the module learns
        // about the value it returns (see r3_client below the module).
        pub fn zero() -> (r: Length)
            ensures
                r@ == 0,  // ◀ R3
        {
            Length { ft: 0, inch: 0 }
        }

        // R4 · in a `&mut self` method, `self` is a mutable reference, and use_type_invariant wants
        // a shared one: `proof { use_type_invariant(&*self); }`. It changes the CONTEXT like R2.
        // Assigning the whole struct, `*self = Length { .. };`, is checked like any literal: its
        // own fields must satisfy inv, and the old ones do not matter. The complement of a length
        // is what is left of 59999 inches.
        pub fn r4_complement(&mut self)
            ensures
                final(self)@ == 59999 - old(self)@,
        {
            // ? proof { use_type_invariant(self); }
            proof { use_type_invariant(&*self); }  // ◀ R4
            let t = 59999 - (12 * self.ft + self.inch as u16);
            *self = Length { ft: t / 12, inch: (t % 12) as u8 };
        }

        // R5 · a field assignment `self.f = e;` in a `&mut self` method adds a GOAL right after
        // that line: inv of the whole struct as it now is, the other fields still holding their
        // old values. So the other fields' bounds must be known (use_type_invariant first), and
        // every single assignment must leave a valid value, even if the next one would repair it.
        pub fn r5_add_inch(&mut self)
            requires
                old(self)@ + 1 < 60000,
            ensures
                final(self)@ == old(self)@ + 1,
        {
            // ? self.ft = self.ft;
            proof { use_type_invariant(&*self); }
            if self.inch == 11 {
                // ? self.inch = 12;
                self.inch = 0;
                self.ft = self.ft + 1;
            } else {
                self.inch = self.inch + 1;
            }
            // ? assert(self.ft < 5000 && self.inch < 12);
        }

        // ==== Part W ==============================================================================

        // W1 · R2 + R4 + R5: add k inches. Ask for inv, compute the new total in u16, split it into
        // feet (t / 12) and inches (t % 12, narrowed to u8), then assign both fields. Each
        // assignment re-checks inv (R5): t / 12 < 5000 by the requires, and the field not yet
        // written still has its old, valid value.
        pub fn w1_stretch(&mut self, k: u8)
            requires
                old(self)@ + k < 60000,
            ensures
                final(self)@ == old(self)@ + k,
        {
            proof { use_type_invariant(&*self); }
            let t = 12 * self.ft + self.inch as u16 + k as u16;
            // ? assert(t == 12 * (t / 12) + t % 12);
            self.ft = t / 12;  // ◀ W1
            self.inch = (t % 12) as u8;  // ◀ W1
        }
    }
}

// R3 (continued) · outside `mod ruler` the view's body and inv are hidden: a client knows exactly
// the `ensures` of the pub fns it calls, and use_type_invariant is refused.
fn r3_client() {
    let mut a = ruler::Length::zero();
    // ? proof { use_type_invariant(&a); }
    a.r5_add_inch();
    // ? assert(a@ == 1);
    let t = a.r2_total();
    assert(t == 1);
}

} // verus!
