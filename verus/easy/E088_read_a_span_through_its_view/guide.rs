/* Guide for E088 (Read a struct through its view).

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
  - From a terminal: `tools/check-file verus/easy/E088_read_a_span_through_its_view/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E088` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Verus basics (fn, requires/ensures, u16/u32, spec arithmetic on int), E005 (overflow-safe
comparison), E030 (tuples), E036 (impl blocks and &self methods).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Score counts the shots of a player: hits and misses. Its abstract value (its view) is the
// pair (hits, attempts) of nats, where attempts = hits + misses.
struct Score {
    hits: u16,
    misses: u16,
}

impl View for Score {
    type V = (nat, nat);

    closed spec fn view(&self) -> (nat, nat) {
        (self.hits as nat, (self.hits + self.misses) as nat)
    }
}

// ==== Part R ==================================================================================

// R1 · `impl View for T { type V = …; closed spec fn view(&self) -> V { … } }` changes the
// CONTEXT: `self@` is shorthand for `self.view()`, and in the module that declares it the body of
// a `closed` view is known. With a tuple view, `self@.0` and `self@.1` are its two components, so
// a contract on `self@.1` is a fact about the fields: here hits + misses, a sum in spec code,
// so it never overflows.
impl Score {
    fn r1_attempts(&self) -> (r: u32)
        ensures
            r == self@.1,
    {
        let mut r: u32 = self.hits as u32;
        // ? assert(r == self@.0);
        // ? assert(r == self@.1);
        r = r + self.misses as u32;  // ◀ R1
        r
    }
}

// R2 · an exec comparison with a sum changes the GOAL LIST: `a + b <= c` on u32 adds the goal
// that a + b fits in u32, although the comparison in a contract (on int) never overflows. Moving
// a term across, `b <= c - a`, never forms the sum; the subtraction adds the goal `0 <= c - a`,
// which here comes from `requires a <= c`.
fn r2_fits(used: u32, add: u32, cap: u32) -> (r: bool)
    requires
        used <= cap,  // ◀ R2
    ensures
        r == (used + add <= cap),
{
    // ? let bad: bool = used + add <= cap;
    add <= cap - used
}

// R3 · a test before a subtraction changes the CONTEXT: after `if x < lo { return false; }` the
// rest of the body knows `lo <= x`, so `x - lo` cannot underflow. In `A && B` the same holds: B is
// checked knowing A, so put the test first.
fn r3_even_above(lo: u32, x: u32) -> (r: bool)
    ensures
        r == (lo <= x && (x - lo) % 2 == 0),
{
    // ? let good: bool = x >= lo && (x - lo) % 2 == 0;
    // ? let bad: bool = (x - lo) % 2 == 0 && x >= lo;
    if x < lo { return false; }  // ◀ R3
    (x - lo) % 2 == 0
}

} // verus!
