/* Guide for M061 (Counter trait).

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
  - From a terminal: `tools/check-file verus/medium/05_traits_generics_closures_iterators/M061_counter_trait/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M061` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Counter, no Simple, no Split).
Assumed: Verus basics (fn, requires/ensures, structs and their fields, u8/u16/u32/u64, spec fn,
&mut parameters with old(x) in ensures).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A trait Level: things with an abstract level (a spec fn with no body in the trait) that can be
// read and lowered by one. Each impl gives level a body; the exec methods' contracts are written
// once, here. In `requires`, `self` is the value at entry; in `ensures`, old(self) is the value at
// entry and final(self) the value at return.
trait Level {
    spec fn level(&self) -> nat;

    fn read(&self) -> (r: u32)
        requires
            self.level() <= u32::MAX,
        ensures
            r == self.level(),
    ;

    fn lower(&mut self)
        requires
            self.level() > 0,  // ◀ R2
        ensures
            final(self).level() == old(self).level() - 1,  // ◀ R4
    ;
}

// Plain implements Level in R1 with level = v.
struct Plain {
    v: u32,
}

// Tenths implements Level in W1 with level = whole * 10 + tenth (a decimal count: whole units
// and tenths; tenth is not bounded by 9, the level formula is all that matters).
struct Tenths {
    whole: u16,
    tenth: u8,
}

// ==== Part R ==================================================================================

// R1 · `impl Level for Plain` changes the GOAL LIST: every exec fn of the trait needs a body here,
// and each body's goal is the trait's `ensures`, with self.level() meaning Plain's level (its body,
// `self.v as nat`, is known inside the impl). The contract is not written again in the impl. In a
// `&mut self` body, `self` is the current value and old(self) the value at entry.
impl Level for Plain {
    spec fn level(&self) -> nat {
        self.v as nat
    }

    fn read(&self) -> (r: u32) {
        self.v
    }

    fn lower(&mut self) {
        // ? assert(self.level() == self.v);
        // ? assert(self.v > 0);
        self.v = self.v - 1;  // ◀ R1
        // ? assert(self.level() == old(self).level() - 1);
    }
}

// R2 · the trait's `requires` changes the CONTEXT of every impl's fn: `self.level() > 0` is known
// at the start of Plain::lower (and of Tenths::lower in W1), with level unfolded, so v > 0 and
// `self.v - 1` cannot underflow. The step is the requires line in the trait above; an impl cannot
// add requires of its own.

// R3 · exec arithmetic adds an OVERFLOW obligation to the GOAL LIST: `*` and `+` on u16 must stay
// below 2^16, which `dollars * 100` need not. Widen each operand to u32 first (`dollars as u32`):
// the bounds that the u16/u8 types give then make the u32 result fit. Casting the result instead
// is too late: the u16 product is checked before the cast. (No step: both probes are the failures.)
fn r3_widen(dollars: u16, cents: u8) -> (r: u32)
    ensures
        r == dollars * 100 + cents,
{
    // ? let bad: u16 = dollars * 100;
    // ? let late: u32 = (dollars * 100) as u32 + cents as u32;
    (dollars as u32) * 100 + cents as u32
}

// R4 · a fn generic over `G: Level` sees only the trait's contracts: G's level has no known body.
// Each call `g.lower()` changes the GOAL LIST (the trait's requires, at g's current value, must
// hold) and then the CONTEXT (the trait's ensures, with old = g before the call and final = g after
// it). The trait's ensures line above is one step: without it a caller knows nothing after a call.
fn r4_lower_twice<G: Level>(g: &mut G)
    requires
        g.level() >= 2,
    ensures
        final(g).level() == old(g).level() - 2,
{
    g.lower();
    // ? assert(g.level() == old(g).level() - 1);
    g.lower();  // ◀ R4
    // ? g.lower();
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: implement Level for Tenths.
//   read: widen both fields to u32 before the arithmetic (R3).
//   lower: a borrow. If tenth is 0, it becomes 9 and whole goes down by one; otherwise tenth goes
//   down by one. whole - 1 cannot underflow: the inherited requires level > 0 (R2) with tenth == 0
//   forces whole >= 1. The goal is the trait's ensures with Tenths's level (R1).
impl Level for Tenths {
    spec fn level(&self) -> nat {
        (self.whole as nat) * 10 + self.tenth as nat
    }

    fn read(&self) -> (r: u32) {
        (self.whole as u32) * 10 + self.tenth as u32
    }

    fn lower(&mut self) {
        if self.tenth == 0 {
            // ? self.tenth = self.tenth - 1;
            // ? assert(self.whole >= 1);
            self.tenth = 9;  // ◀ W1
            self.whole = self.whole - 1;  // ◀ W1
        } else {
            self.tenth = self.tenth - 1;  // ◀ W1
        }
    }
}

// W2 · R4 with two methods: a generic client that lowers, then reads. Every requires of a call must come from
// the client's own requires or from an earlier call's ensures: lower needs level > 0 (from the
// first requires line), and read needs level <= u32::MAX after lowering (from the second).
fn w2_lower_then_read<G: Level>(g: &mut G) -> (r: u32)
    requires
        1 <= g.level(),  // ◀ W2
        g.level() <= 1000,  // ◀ W2
    ensures
        r == old(g).level() - 1,
{
    g.lower();
    // ? assert(g.level() < 1000);
    g.read()
}

} // verus!
