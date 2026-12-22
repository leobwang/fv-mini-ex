/* Guide for E150 (Fixed timestep: how many physics steps this frame).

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
  - From a terminal: `tools/check-file verus/easy/E150_fixed_timestep_accumulator/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E150` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a speed limiter, a
coin counter, a car's odometer).
Assumed: Verus basics (fn, spec fn, requires/ensures, if/else, u64, structs, `&mut self` methods
with old(self) and final(self)).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
const TOP: u64 = 120;       // the highest speed a limiter allows, km/h
const QUARTER: u64 = 25;    // a quarter coin, in cents

// The speed a limiter lets through when the driver asks for v.
spec fn allowed(v: u64) -> int {
    if v <= TOP { v as int } else { TOP as int }
}

// An odometer whose display has three digits: after 999 km it starts again at 000. The ghost
// field total is the true distance. It exists only for proofs and is erased when compiling.
struct Odometer {
    shown: u64,
    trips: u64,
    total: Ghost<int>,
}

impl Odometer {
    // ok(): the display is the true distance modulo 1000, and trips has a fixed bound.
    spec fn ok(&self) -> bool {
        &&& self.trips < 1_000_000
        &&& self.shown == self.total@ % 1000
    }
}

// ==== Part R ==================================================================================

// R1 · a clamp `if v > TOP { v = TOP; }` changes the CONTEXT: after the `if` the verifier knows what
// holds on both paths, so v <= TOP, and v is exactly allowed(want). The bound also makes the next
// `+` safe. `allowed` is a spec fn: contracts use it, and exec code computes the same value itself.
fn r1_clamp(want: u64) -> (v: u64)
    ensures
        v == allowed(want),
{
    let mut v = want;
    // ? let bad: u64 = v + 10;
    if v > TOP { v = TOP; }  // ◀ R1
    // ? let good: u64 = v + 10;
    // ? assert(v == want);
    v
}

// R2 · `x / K` and `x % K` with a constant K change the CONTEXT: x == x / K * K + x % K and
// x % K < K are known with no step. The quotient counts the whole groups of K, the remainder is
// what is left, and together they lose nothing.
fn r2_split(cents: u64) -> (r: (u64, u64))
    ensures
        r.0 * QUARTER + r.1 == cents,
        r.1 < QUARTER,
{
    let coins = cents / QUARTER;
    let mut rest: u64 = 0;
    // ? assert(coins * QUARTER <= cents);
    // ? assert(coins * QUARTER == cents);
    rest = cents % QUARTER;  // ◀ R2
    (coins, rest)
}

impl Odometer {
    // R3 · a predicate on the state, `requires old(self).ok()` and `ensures final(self).ok()`, changes
    // the CONTEXT at the start (its bounds and equations are known) and the GOAL LIST at the end
    // (they must hold again). At the start ok() gives shown < 1000, so adding to shown is safe. At the
    // end the new trips must be below 1_000_000 again, so a second `requires` asks for room.
    fn r3_new_trip(&mut self)
        requires
            old(self).ok(),  // ◀ R3
            old(self).trips + 1 < 1_000_000,  // ◀ R3
        ensures
            final(self).ok(),
            final(self).trips == old(self).trips + 1,
    {
        // ? let far: u64 = self.shown + 500;
        self.trips = self.trips + 1;
    }

    // R4 · `proof { self.total@ = e; }` changes the CONTEXT: the Ghost<int> field total gets the spec
    // value e, an int, which never overflows. The verifier does not update a ghost field by itself:
    // when the exec fields change, a predicate that links them to total holds again only after the
    // ghost field has been updated too.
    fn r4_drive(&mut self, km: u64)
        requires
            old(self).ok(),
            km <= 500,
        ensures
            final(self).ok(),
            final(self).total@ == old(self).total@ + km,
    {
        self.shown = (self.shown + km) % 1000;
        // ? assert(self.total@ == old(self).total@);
        // ? assert(self.ok());
        proof { self.total@ = self.total@ + km; }  // ◀ R4
        // ? assert(self.shown == self.total@ % 1000);
    }
}

} // verus!
