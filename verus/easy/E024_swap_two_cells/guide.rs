/* Guide for E024 (Swap two cells).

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
  - From a terminal: `tools/check-file verus/easy/E024_swap_two_cells/guide.rs` verifies the file as
    it stands; `tools/guide_sync.py -v verus E024` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no swap).
Assumed: Verus basics (fn, requires/ensures, u64, assert).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A trip counter behind a mutable reference (reset to 0); a water tank: its level is raised
// to a new value x, and a second cell records how much it rose; two counters, `pending` and
// `done`, where everything pending is moved over to done.

// ==== Part R ==================================================================================

// R1 · `*c = e;` (a write through a `&mut` parameter) changes the CONTEXT: afterwards `*c == e`.
// In the body `*c` is always the CURRENT value. In `ensures`, `*final(c)` is the value on return
// (after the last write) and `*old(c)` the value on entry; a bare `*c` there is an error. Before
// the first write, current and entry value agree.
fn r1_reset(trip: &mut u64)
    ensures
        *final(trip) == 0,
{
    // ? assert(*trip == *old(trip));
    *trip = 0;  // ◀ R1
    // ? assert(*trip == 0);
}

// R2 · a temporary `let t = *c;` changes the CONTEXT: t keeps c's entry value (t == *old(c))
// after `*c` is overwritten. `old(c)` is spec code: an `assert` may use it, exec code may not, so
// a value that a later line needs is saved before the write destroys it. In `requires`, `*c` is
// the value on entry. Raise a tank's level to x and record how much it rose. Turning the step off
// only skips a write (R1's error); the last probe, which reads the overwritten cell instead of the
// temporary, is the temporary's real experiment.
fn r2_raise(level: &mut u64, rise: &mut u64, x: u64)
    requires
        *level <= x,
    ensures
        *final(level) == x,
        *final(rise) == x - *old(level),
{
    let before = *level;
    *level = x;
    // ? assert(*level == *old(level));
    // ? assert(before == *old(level));
    *rise = x - before;  // ◀ R2
    // ? *rise = x - *level;
}

// ==== Part W ==================================================================================

// W1 · R2 then R1, in the skeleton's order: move everything pending into done. Save pending's
// entry value (R2), clear pending (R1), then add the saved value to done (R1): the last write
// needs a value the first write destroyed.
fn w1_move_all(pending: &mut u64, done: &mut u64)
    requires
        *done + *pending <= u64::MAX,
    ensures
        *final(pending) == 0,
        *final(done) == *old(done) + *old(pending),
{
    let moved = *pending;
    *pending = 0;
    // ? assert(*done + *pending == *old(done) + *old(pending));
    // ? assert(*done + moved == *old(done) + *old(pending));
    *done = *done + moved;  // ◀ W1
}

} // verus!
