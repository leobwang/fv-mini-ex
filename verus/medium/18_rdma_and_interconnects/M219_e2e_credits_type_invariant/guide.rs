/* Guide for M219 (End-to-end credits from lossy ACKs).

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
  - From a terminal: `tools/check-file verus/medium/18_rdma_and_interconnects/M219_e2e_credits_type_invariant/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M219` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a flood gauge whose readings
arrive late, not a sender or its counters).
Assumed: Verus basics (fn, requires/ensures, structs, &mut self with old/final, u32/u64 and
overflow checks, spec fn, proof fn, proof { } blocks), Rust modules (`mod m { pub ... }`,
private fields), and a struct type invariant with use_type_invariant on &self and &mut self
(E064, E089, E090).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// All of them live in `mod gym`, so their fields are private: code outside the module reads them
// only through the `pub closed spec fn` observers, whose bodies it cannot see.
//   Locker: a bank of lockers, taken of them in use out of total. Type invariant taken <= total.
//   Ruler:  a marked span [lo, hi] on a ruler. Type invariant lo <= hi.
//   Meter:  ticks, an exec counter, and real, a Ghost value that only the spec sees.
//   Gauge:  top, the highest reading received so far (no invariant).
mod gym {
    use vstd::prelude::*;

    pub struct Locker {
        taken: u32,
        total: u32,
    }

    pub struct Ruler {
        lo: u32,
        hi: u32,
    }

    pub struct Meter {
        ticks: u64,
        real: Ghost<nat>,
    }

    pub struct Gauge {
        top: u32,
    }

    pub struct Flood {
        mark: u32,
        peak: Ghost<nat>,
    }

    impl Locker {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            self.taken <= self.total
        }

        pub closed spec fn taken_spec(self) -> nat {
            self.taken as nat
        }

        pub closed spec fn total_spec(self) -> nat {
            self.total as nat
        }

        // ==== Part R ==========================================================================

        // R1 · `proof { use_type_invariant(self); }` on a `&self` changes the CONTEXT: inv of the
        // value you are handed is not known by itself, even though every Locker satisfies it.
        // After the call, taken <= total is known, so the u32 subtraction cannot go below 0.
        pub fn r1_free(&self) -> (r: u32)
            ensures
                r == self.total_spec() - self.taken_spec(),
        {
            proof { use_type_invariant(self); }  // ◀ R1
            self.total - self.taken
        }

        // R2 · on a `&mut self` the call is `use_type_invariant(&*self)` and changes the CONTEXT
        // the same way, for the value at the start of the method. `self` there is a mutable
        // reference, not a struct, so `use_type_invariant(self)` is rejected.
        pub fn r2_clear(&mut self) -> (r: u32)
            ensures
                r == old(self).total_spec() - old(self).taken_spec(),
                final(self).taken_spec() == 0,
        {
            // ? proof { use_type_invariant(self); }
            proof { use_type_invariant(&*self); }  // ◀ R2
            let r = self.total - self.taken;
            self.taken = 0;
            r
        }
    }

    impl Meter {
        pub closed spec fn real_spec(self) -> nat {
            self.real@
        }

        // R3 · a `Ghost<nat>` field and a `Ghost(t): Ghost<nat>` parameter change the CONTEXT:
        // `self.real = Ghost(t);` is an exec line that only the spec sees, and afterwards
        // `self.real@ == t` is known. t is a spec value: exec code cannot read it.
        pub fn r3_sync(&mut self, Ghost(t): Ghost<nat>)
            ensures
                final(self).real_spec() == t,
        {
            // ? let copy = t;
            self.real = Ghost(t);  // ◀ R3
            self.ticks = 0;
        }
    }

    impl Ruler {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            self.lo <= self.hi
        }

        pub closed spec fn lo_spec(self) -> nat {
            self.lo as nat
        }

        pub closed spec fn hi_spec(self) -> nat {
            self.hi as nat
        }

        // R4 · an assignment to a field of a struct with a type invariant changes the GOAL LIST:
        // right after it, inv of the whole struct is a goal ("value may fail to meet its declared
        // type invariant after assignment"), every conjunct, also those about fields the line did
        // not touch. So when two fields move, their order matters: here both ends move up to v,
        // and hi has to go first. The old inv (lo <= hi <= v) is what proves the first goal.
        // No ◀ step here: the probe `self.lo = v;` (the wrong order) is the experiment. A
        // whole-struct `*self = Ruler { lo: v, hi: v };` would have a single inv goal instead.
        pub fn r4_move_to(&mut self, v: u32)
            requires
                old(self).hi_spec() <= v,
            ensures
                final(self).lo_spec() == v,
                final(self).hi_spec() == v,
        {
            proof { use_type_invariant(&*self); }
            // ? self.lo = v;
            self.hi = v;
            // ? assert(self.lo <= self.hi);
            self.lo = v;
        }
    }

    impl Gauge {
        pub closed spec fn top_spec(self) -> nat {
            self.top as nat
        }

        // R5 · a MAX over readings that may arrive late or twice changes the GOAL LIST of one
        // path only: the update is guarded, so a late (smaller) reading takes the empty else
        // path and must leave top unchanged. Trusting the latest reading fails when it is late.
        pub fn r5_report(&mut self, x: u32)
            ensures
                final(self).top_spec() == if x > old(self).top_spec() { x as nat } else {
                    old(self).top_spec()
                },
        {
            // ? self.top = x;
            if x > self.top { self.top = x; }  // ◀ R5
        }
    }

    // R6 · a `proof fn` with a `tracked` parameter can call `use_type_invariant` too, and turn the
    // private inv into a public fact about the closed observers. The parameter must be `tracked`
    // (a spec parameter cannot be handed to use_type_invariant). It changes the CONTEXT of every
    // caller: outside `mod gym`, taken_spec() and total_spec() are only names, and this lemma is
    // the only way to learn taken <= total.
    pub proof fn r6_fits(tracked l: &Locker)
        ensures
            l.taken_spec() <= l.total_spec(),
    {
        use_type_invariant(l);  // ◀ R6
    }

    // ? pub proof fn r6_spec_param(l: &Locker) { use_type_invariant(l); }

    impl Flood {
        pub closed spec fn mark_spec(self) -> nat {
            self.mark as nat
        }

        pub closed spec fn peak_spec(self) -> nat {
            self.peak@
        }

        // ==== Part W ==========================================================================

        // W1 · R3 + R5: a flood gauge. mark is the highest water reading received so far;
        // readings may arrive late, twice, or not at all. peak is the true highest level so far,
        // which only the spec sees. A reading x was taken at some earlier time, so x <= n, the
        // true peak now. Record both: the ghost peak (R3) and the max (R5).
        pub fn w1_record(&mut self, x: u32, Ghost(n): Ghost<nat>)
            requires
                x <= n,
                old(self).peak_spec() <= n,
            ensures
                final(self).mark_spec() == if x > old(self).mark_spec() { x as nat } else {
                    old(self).mark_spec()
                },
                final(self).peak_spec() == n,
        {
            self.peak = Ghost(n);  // ◀ W1
            if x > self.mark { self.mark = x; }  // ◀ W1
        }
    }
}

// R6 (the caller) · outside the module the observers are closed: nothing is known about them
// until the lemma is called. A `&Locker` exec value can be passed where `tracked` is expected.
fn r6_client(l: &gym::Locker)
    ensures
        l.taken_spec() <= l.total_spec(),
{
    // ? assert(l.taken_spec() <= l.total_spec());
    // ? proof { use_type_invariant(l); }
    proof { gym::r6_fits(l); }  // ◀ R6
}

} // verus!
