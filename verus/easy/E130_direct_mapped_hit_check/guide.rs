/* Guide for E130 (Direct-mapped hit check).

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
  - To try a SKELETON checkpoint, copy problem.rs and check the copy with `tools/check-file <copy>`.
  - From a terminal: `tools/check-file verus/easy/E130_direct_mapped_hit_check/guide.rs` verifies the
    file as it stands; `tools/guide_sync.py -v verus E130` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no cache, no sets or tags).
Assumed: Verus basics (fn, requires/ensures, u32/u64, Vec and v@, spec fn) and E044 (a narrowing
cast is exact only when the value fits).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A time t in seconds (a u64). hour_of(t) is its hour of the day, 0..23, and day_of(t) is the
// number of whole days since time 0. Both are plain (non-recursive) spec fns, so wherever one is
// written the verifier knows its formula.
spec fn hour_of(t: u64) -> int { (t as int / 3600) % 24 }
spec fn day_of(t: u64) -> int { t as int / 86400 }

// ==== Part R ==================================================================================

// R1 · reading `v[i]` from a Vec adds a GOAL: `i < v.len()` ("precondition not satisfied" at the
// read). The verifier proves it from what the context says about the length (a `requires`) and
// about `i`. Afterwards the value read is `v@[i]`, so `r == v[i as int]` in the ensures holds.
fn r1_read(v: &Vec<u32>, i: usize) -> (r: u32)
    requires
        v.len() == 24,  // ◀ R1
        i < 24,
    ensures
        r == v[i as int],
{
    // ? assert(i < v.len());
    v[i]
}

// R2 · `e as usize` from a u64 is a NARROWING cast: usize may be 32 bits, so the verifier knows
// `e as usize == e` only when e is known to be small (E044). Reduce first, then cast: after
// `h = h % 24` the CONTEXT has h < 24, so `h as usize` is exactly h, a valid index, and equal to
// the spec formula hour_of(t). Casting first and reducing afterwards gives an index in range but
// of an unknown value.
fn r2_hour_slot(v: &Vec<u32>, t: u64) -> (r: u32)
    requires
        v.len() == 24,
    ensures
        r == v[hour_of(t)],
{
    // ? assert(t as usize == t);
    // ? assert((t as usize) % 24 == t % 24);
    let mut h: u64 = t / 3600;
    h = h % 24;  // ◀ R2
    // ? assert(h as usize == hour_of(t));
    v[h as usize]
}

// ==== Part W ==================================================================================

// W1 · R2 + R1, two tables read at one computed slot: booked[h] says whether hour h of the day has
// a booking and day[h] says for which day. "Booked right now" is the slot of hour_of(t) being
// booked for day_of(t). The slot is computed once, reduced before the cast (R2), and both reads
// are in bounds by the two length `requires` (R1).
fn w1_booked_now(day: &Vec<u64>, booked: &Vec<bool>, t: u64) -> (r: bool)
    requires
        day.len() == 24,  // ◀ W1
        booked.len() == 24,
    ensures
        r == (booked[hour_of(t)] && day[hour_of(t)] == day_of(t)),
{
    let h = ((t / 3600) % 24) as usize;
    // ? let h = (t / 3600) as usize % 24;
    booked[h] && day[h] == t / 86400
}

} // verus!
