/* Guide for E020 (Checked double subtraction).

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
  - From a terminal: `tools/check-file verus/easy/E020_checked_double_subtraction/guide.rs` verifies
    the file as it stands; `tools/guide_sync.py -v verus E020` runs every experiment and prints what
    it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Verus basics (fn, requires/ensures, if/else, u32/u64, spec arithmetic on int), and E005
(the overflow and underflow goals of exec + and -).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries work on plain u32 parameters (two positions, a count, an optional score).

// ==== Part R ==================================================================================

// R1 · `A && B` in exec code changes the CONTEXT of B: B is evaluated only when A is true
// (short-circuit), so B's overflow and underflow goals are proved knowing A. A test written to the
// left of && can make the arithmetic on its right safe. In spec code (ensures, assert) x - y is an
// int and may be negative; in exec code on u32 it must not go below 0. Here: are x and y an even
// distance apart, with x at least y?
fn r1_gap_is_even(x: u32, y: u32) -> (r: bool)
    ensures
        r == (y <= x && (x - y) % 2 == 0),
{
    // ? assert(x - y >= 0);
    // ? let bad: u32 = x - y;
    y <= x &&  // ◀ R1
    (x - y) % 2 == 0
}

// R2 · `Some(v)` and `None` build an `Option<T>` as in Rust; in spec code `r is Some` and
// `r is None` test the variant, and `r->0` is the value inside a Some (its field 0). An ensures
// written with them adds to the GOAL LIST: every return must pick the right variant, and a Some
// must carry the right value (`r->0` of a None means nothing, so it is used only under
// `r is Some ==>`). Here: half of x, when x is even.
fn r2_half(x: u32) -> (r: Option<u32>)
    ensures
        r is Some <==> x % 2 == 0,
        r is Some ==> r->0 + r->0 == x,
{
    if x % 2 == 0 { return Some(x / 2); }  // ◀ R2
    // ? assert(x % 2 == 1);
    None
}

// R3 · `match o { Some(v) => …, None => … }` changes the CONTEXT of each arm: the Some arm knows
// `o is Some` and `v == o->0`, the None arm knows `o is None`. So a fact stated about `o->0` under
// `o is Some ==>` (here a requires) is usable for v in the Some arm. Here: one more than the score
// inside o, or 0 when there is none.
fn r3_next(o: Option<u32>) -> (r: u32)
    requires
        o is Some ==> o->0 < 1000,  // ◀ R3
    ensures
        o is Some ==> r == o->0 + 1,
        o is None ==> r == 0,
{
    match o {
        Some(v) => {
            // ? assert(o is Some && v == o->0);
            v + 1
        },
        None => 0,
    }
}

} // verus!
