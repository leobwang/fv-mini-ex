/* Guide for M253 (F_DUPFD: lowest free descriptor).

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
  - From a terminal: `tools/check-file verus/medium/21_kernel_services/M253_fcntl_dupfd_lowest_free/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M253` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (parking bays stand for
descriptor slots, ticket numbers for open files).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, loop isolation, Vec and
v@, Option, Result, an enum, spec fn), and from E025: a `&mut Vec` parameter with old(v) and
final(v), v.set(i, x), and restating a Vec's length in a loop that sets it.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A car park of BAYS bays. bays[k] == Some(t) when bay k holds the car with ticket t, and None
// when bay k is free. Ticket 0 is never issued.
pub const BAYS: usize = 12;

pub enum BayErr {
    BadTicket,
    NoSuchBay,
}

// The error parking ticket t in bay k must report, or None when it may go ahead.
pub open spec fn bay_err(t: u16, k: int) -> Option<BayErr> {
    if t == 0 {
        Some(BayErr::BadTicket)
    } else if k >= BAYS {
        Some(BayErr::NoSuchBay)
    } else {
        None
    }
}

// ==== Part R ==================================================================================

// R1 · error precedence changes the GOAL LIST. With the errors frozen as a spec fn returning
// Option<error>, the ensures `r matches Err(e) ==> err(..) == Some(e)` and
// `r is Ok ==> err(..) is None` are goals at every return. Early returns in the spec fn's order
// prove them: each `return Err(..)` knows the tests above it failed. Testing in another order
// returns the wrong error when two conditions hold at once.
fn r1_check(t: u16, k: usize) -> (r: Result<(), BayErr>)
    ensures
        r matches Err(e) ==> bay_err(t, k as int) == Some(e),
        r is Ok ==> bay_err(t, k as int) is None,
{
    // ? if k >= BAYS { return Err(BayErr::NoSuchBay); }
    if t == 0 { return Err(BayErr::BadTicket); }  // ◀ R1
    if k >= BAYS {
        return Err(BayErr::NoSuchBay);
    }
    Ok(())
}

// R2 · a loop whose body may call v.set(..) changes the CONTEXT: v is a variable the loop
// modifies, even when the set is followed by a `return`. Inside the loop the verifier then knows
// nothing about v except what the invariant says. The length line is E025's; `v@ == old(v)@`
// says the scan itself changes nothing, which the return after the loop needs.
fn r2_take_first(bays: &mut Vec<Option<u16>>, t: u16) -> (found: bool)
    requires
        old(bays).len() == BAYS,
    ensures
        !found ==> final(bays)@ == old(bays)@,
{
    for i in 0..BAYS
        invariant
            bays.len() == BAYS,
            bays@ == old(bays)@,  // ◀ R2
    {
        if bays[i].is_none() {
            bays.set(i, Some(t));
            return true;
        }
    }
    false
}

// R3 · the search invariant "every bay scanned so far is taken",
// `forall|j: int| 0 <= j < i ==> v[j] is Some`, changes the GOAL LIST. At a `return` of the
// first free bay i it gives "i is the lowest free bay". After the loop it holds at i = v.len(),
// which says no bay is free: the "not found" result is then proved, not just claimed.
fn r3_first_free(bays: &Vec<Option<u16>>) -> (r: Option<usize>)
    ensures
        r matches Some(k) ==> k < bays.len() && bays[k as int] is None,
        r matches Some(k) ==> forall|j: int| 0 <= j < k ==> bays[j] is Some,
        r is None ==> forall|j: int| 0 <= j < bays.len() ==> bays[j] is Some,
{
    for i in 0..bays.len()
        invariant
            forall|j: int| 0 <= j < i ==> bays[j] is Some,  // ◀ R3
    {
        if bays[i].is_none() {
            // ? assert(bays[i as int] is None);
            return Some(i);
        }
    }
    None
}

// R4 · a value read before a loop changes the CONTEXT only up to the loop. `let x = v[k];` gives
// x == v[k], a fact from before the loop, so loop isolation drops it inside. Where a `return`
// inside the loop needs it, restate it in the invariant (with k's bound). After the loop the
// fact is known again, so a return there needs nothing.
fn r4_first_twin(v: &Vec<u16>, k: usize) -> (r: usize)
    requires
        k < v.len(),
    ensures
        r <= k,
        v[r as int] == v[k as int],
{
    let x = v[k];
    for i in 0..k
        invariant
            k < v.len(),
            x == v[k as int],  // ◀ R4
    {
        if v[i] == x {
            return i;
        }
    }
    k
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 on a range that starts at `from`: a tow truck clears the FIRST TAKEN bay at or
//   after bay `from` and returns it, or reports that every bay from there on is free (None).
//   The search runs the other way round from R3 (it looks for a taken bay) and writes None.
//   An empty range `from >= BAYS` is returned first: `for i in from..BAYS` with from > BAYS does
//   not start at i == from, so the search invariant could not be proved before the loop.
fn w1_tow_from(bays: &mut Vec<Option<u16>>, from: usize) -> (r: Option<usize>)
    requires
        old(bays).len() == BAYS,
    ensures
        r is None ==> final(bays)@ == old(bays)@,
        r is None ==> forall|j: int| from <= j < BAYS ==> old(bays)[j] is None,
        r matches Some(k) ==> from <= k < BAYS && old(bays)[k as int] is Some,
        r matches Some(k) ==> final(bays)@ == old(bays)@.update(k as int, None),
{
    if from >= BAYS { return None; }  // ◀ W1
    for i in from..BAYS
        invariant
            bays.len() == BAYS,
            bays@ == old(bays)@,  // ◀ W1
            forall|j: int| from <= j < i ==> old(bays)[j] is None,  // ◀ W1
    {
        if bays[i].is_some() {
            bays.set(i, None);
            return Some(i);
        }
    }
    None
}

} // verus!
