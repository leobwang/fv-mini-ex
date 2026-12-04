/* Guide for E141 (Tick and lot validation).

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
  - From a terminal: `tools/check-file verus/easy/E141_tick_lot_validation/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E141` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a record in a buffer: its
offset on an alignment grid, its length bounded by a capacity).
Assumed: Verus basics (fn, requires/ensures, let, if, u64, bool expressions).
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · exec `x % d` with a VARIABLE divisor adds the goal d != 0 to the GOAL LIST ("possible
// division by zero"); it has no overflow goal. A `requires d > 0` puts d != 0 in the CONTEXT and
// discharges it. Without a `requires`, a test can: in `d > 0 && x % d == 0` the right side is
// evaluated only when the left side is true, so it is checked knowing d > 0. In the other order
// the `%` comes first and its goal fails. Exec `%` on unsigned integers means the same as `%` in
// the `ensures`.
fn r1_divides(x: u64, d: u64) -> (r: bool)
    requires
        d > 0,
    ensures
        r <==> x % d == 0,
{
    // ? assert(d != 0);
    x % d == 0
}

fn r1_tested(x: u64, d: u64) -> (r: bool)
    ensures
        r <==> (d > 0 && x % d == 0),
{
    // ? let bad: bool = x % d == 0;
    // ? let bad: bool = x % d == 0 && d > 0;
    d > 0 && x % d == 0
}

// R2 · `ensures r <==> P` on a bool result adds TWO goals to the GOAL LIST at every return:
// r ==> P (never accept wrongly) and P ==> r (never reject wrongly). A constant `false` (reject
// everything) or a constant `true` fails one of them, and so does a reject branch for a case
// that P allows, or a missing one for a case that P rules out.
fn r2_iff(n: u64, cap: u64) -> (r: bool)
    ensures
        r <==> (n > 0 && n <= cap),
{
    // ? return false;
    // ? return true;
    if n == 0 {
        return false;  // ◀ R2
    }
    n <= cap
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: a record at byte offset off with length len fits a buffer when len > 0, off is
// on the alignment grid (a multiple of align > 0) and len <= cap. Each rule is one bool
// expression and the rules are joined with `&&`; dropping any of them breaks the `<==>`.
fn w1_record_ok(off: u64, len: u64, align: u64, cap: u64) -> (ok: bool)
    requires
        align > 0,
    ensures
        ok <==> (len > 0 && off % align == 0 && len <= cap),
{
    len > 0
        && off % align == 0  // ◀ W1
        && len <= cap  // ◀ W1
}

} // verus!
