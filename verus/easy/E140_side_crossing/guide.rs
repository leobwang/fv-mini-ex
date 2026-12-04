/* Guide for E140 (Does the order cross?).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part
    the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E140_side_crossing/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E140` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a thermostat mode instead of an
order side, a room temperature and a setpoint instead of prices).
Assumed: Verus basics (fn, requires/ensures, let, if, u64, bool), and Rust enums and match.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A thermostat is in one of two modes. In Heat mode it runs while the room is colder than the
// setpoint; in Cool mode it runs while the room is warmer than the setpoint.
#[derive(Clone, Copy)]
pub enum Mode {
    Heat,
    Cool,
}

// ==== Part R ==================================================================================

// R1 · a spec `match` on an enum in an `ensures` changes the GOAL: its value is the arm of the
// variant the value has, so the goal is "if m is Heat, the Heat arm; if m is Cool, the Cool arm".
// Where the context knows the variant (from a `requires`, an `if`, or an exec match arm), only
// that arm's formula is left to prove. `m is Heat` is the spec test for a variant.
fn r1_spec_match(m: Mode, a: u64, b: u64) -> (r: u64)
    requires
        m is Heat,  // ◀ R1
    ensures
        r == match m { Mode::Heat => a, Mode::Cool => b },
{
    // ? assert(m == Mode::Heat);
    // ? assert(!(m is Cool));
    a
}

// R2 · an exec `match` on an enum changes the CONTEXT: inside the arm `Mode::Heat => …` the
// verifier knows `m is Heat`, and inside a later arm it knows that every earlier arm did not
// match (with two variants, a `_` arm knows `m is Cool`). Each arm's code is checked against the
// ensures with the variant fixed.
fn r2_exec_match(m: Mode) -> (code: u8)
    ensures
        m is Heat ==> code == 1,
        m is Cool ==> code == 2,
{
    let mut code: u8 = 2;
    match m {
        Mode::Heat => {
            // ? assert(m is Heat);
            // ? assert(m == Mode::Cool);
            code = 1;  // ◀ R2
        },
        _ => {
            // ? assert(m is Cool);
        },
    }
    code
}

// R3 · `ensures r <==> P` on a bool result changes the GOAL LIST: two goals at every return,
// r ==> P (return true only when P holds) and P ==> r (return true whenever P holds). The constant
// false meets the first and fails the second, and so does a comparison that is off at the
// boundary: `t > lo` is false at t == lo, where P = (t >= lo) is true.
fn r3_iff(t: u64, lo: u64) -> (r: bool)
    ensures
        r <==> t >= lo,
{
    // ? return false;
    // ? return t > lo;
    t >= lo
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: does the thermostat run? One exec match on the mode; each arm sets r to that
// mode's condition (R2), which is the arm of the spec match the ensures picks (R1), with the exact
// comparison the <==> asks for (R3).
fn w1_runs(m: Mode, temp: u64, set: u64) -> (r: bool)
    ensures
        r <==> match m { Mode::Heat => temp < set, Mode::Cool => temp > set },
{
    let mut r = false;
    match m {
        Mode::Heat => {
            r = temp < set;  // ◀ W1
            // ? r = temp > set;
        },
        Mode::Cool => {
            r = temp > set;  // ◀ W1
        },
    }
    r
}

} // verus!
