/* Guide for M092 (Device bring-up typestate with a ghost variable).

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
  - From a terminal: `tools/check-file verus/medium/07_ghost_and_tracked_resources/M092_device_typestate_ghost_var/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M092` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Ctrl, no DevState).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, enums,
u32, spec fn, proof fn, proof { } blocks), E073 (GhostVarAuth/GhostVar: new, agree and update on
bare halves), M086 (Tracked<T> in parameters, results and patterns) and M087 (.borrow_mut() on a
Tracked field, a wf-style predicate that must hold again at the return).
*/
use vstd::prelude::*;
use vstd::resource::ghost_var::{GhostVarAuth, GhostVar};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Lamp is an exec struct: `watts`, what the bulb draws, is a run-time number. `mode` is the
// authority half of a ghost variable holding the lamp's Mode. The other half, a GhostVar<Mode>
// called the switch, is held by whoever may turn the lamp on or off. ok() says the number
// matches the mode: an Off lamp draws nothing, an On lamp draws something.
enum Mode {
    Off,
    On,
}

struct Lamp {
    watts: u32,
    mode: Tracked<GhostVarAuth<Mode>>,
}

impl Lamp {
    spec fn ok(&self) -> bool {
        match self.mode@@ {
            Mode::Off => self.watts == 0,
            Mode::On => self.watts > 0,
        }
    }
}

// ==== Part R ==================================================================================

// R1 · `let tracked (a, s) = GhostVarAuth::<Mode>::new(m);` in an exec fn changes the CONTEXT:
// a and s are the two halves of one fresh ghost variable, with a.id() == s.id(), a@ == m and
// s@ == m. A bare `let tracked` is proof code, so it may stand in an exec body without a
// `proof { }` block (new is a proof fn). Wrap each half as Tracked(..) to put it in a struct
// field or a result. There is no step to toggle: without the line, a and s do not exist.
fn r1_new_pair() -> (r: (Tracked<GhostVarAuth<Mode>>, Tracked<GhostVar<Mode>>))
    ensures
        r.0@.id() == r.1@.id(),
        r.0@@ == Mode::On,
        r.1@@ == Mode::On,
{
    let tracked (a, s) = GhostVarAuth::<Mode>::new(Mode::On);
    // ? assert(a.id() == s.id() && a@ == s@);
    // ? let tracked (_, s) = GhostVarAuth::<Mode>::new(Mode::On);
    (Tracked(a), Tracked(s))
}

// R2 · `proof { l.mode.borrow_mut().update(s, m); }` changes the CONTEXT. The authority sits in a
// Tracked field behind &mut l, so it is lent out with .borrow_mut() (as in M087); the switch s
// came in as Tracked(s): Tracked<&mut GhostVar<Mode>>, so s is already a `&mut` and is passed on
// as it is. The call's requires (the ids are equal) is a GOAL. Afterwards both halves hold m,
// both ids are unchanged, AND the halves are known to have agreed before the call: what the
// switch said about the old mode is now known about old(l).mode@@.
fn r2_switch_on(l: &mut Lamp, Tracked(s): Tracked<&mut GhostVar<Mode>>)
    requires
        old(s).id() == old(l).mode@.id(),
        old(s)@ == Mode::Off,
    ensures
        final(s)@ == Mode::On,
        final(l).mode@@ == Mode::On,
        final(s).id() == final(l).mode@.id(),
        old(l).mode@@ == Mode::Off,
{
    // ? assert(old(l).mode@@ == Mode::Off);
    proof { l.mode.borrow_mut().update(s, Mode::On); }  // ◀ R2
}

// R3 · `proof { l.mode.borrow().agree(s); }` changes the CONTEXT: it adds l.mode@@ == s@. A shared
// borrow of the authority is enough (agree only reads), and s is a `&GhostVar` here. Its
// requires (the ids are equal) is a GOAL. Before the call, the switch's value says nothing about
// the lamp; after it, ok() turns "the switch says On" into a fact about the exec field watts.
fn r3_draw(l: &Lamp, Tracked(s): Tracked<&GhostVar<Mode>>) -> (w: u32)
    requires
        l.ok(),
        s.id() == l.mode@.id(),
        s@ == Mode::On,
    ensures
        w > 0,
{
    // ? assert(l.watts > 0);
    proof { l.mode.borrow().agree(s); }  // ◀ R3
    l.watts
}

// ==== Part W ==================================================================================

// W1 · R2 + the exec field following it: switch a lamp off from whatever mode it is in. The
// update changes the ghost value (R2); watts must then match the new mode, so ok() holds again at
// the return. The ids are kept, so the caller can use the switch on this lamp again.
fn w1_switch_off(l: &mut Lamp, Tracked(s): Tracked<&mut GhostVar<Mode>>)
    requires
        old(l).ok(),
        old(s).id() == old(l).mode@.id(),
    ensures
        final(l).ok(),
        final(s)@ == Mode::Off,
        final(s).id() == old(s).id(),
        final(l).mode@.id() == old(l).mode@.id(),
{
    proof { l.mode.borrow_mut().update(s, Mode::Off); }  // ◀ W1
    l.watts = 0;  // ◀ W1
}

// W2 · R3 + an exec write that is right in one mode only: put a new bulb into a lamp that is On.
// An Off lamp must draw 0, so watts = w keeps ok() only if the lamp is On, and only the switch
// says so. agree works the same through a borrow of a field of `&mut l`.
fn w2_new_bulb(l: &mut Lamp, Tracked(s): Tracked<&GhostVar<Mode>>, w: u32)
    requires
        old(l).ok(),
        s.id() == old(l).mode@.id(),
        s@ == Mode::On,
        w > 0,
    ensures
        final(l).ok(),
        final(l).watts == w,
{
    proof { l.mode.borrow().agree(s); }  // ◀ W2
    l.watts = w;
}

} // verus!
