/* Guide for E003 (Clamp).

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
  - From a terminal: `tools/check-file verus/easy/E003_clamp/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E003` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Verus basics (fn, requires/ensures, if/else, u32/u64/i64, spec arithmetic on int).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// unit_price(qty) = the price of one item when qty items are bought: 8 from 100 items on, else 10.
pub open spec fn unit_price(qty: int) -> int {
    if qty >= 100 { 8 } else { 10 }
}

// A module `fees` with one open and one closed spec fn, and a lemma that states the closed one.
mod fees {
    use vstd::prelude::*;

    // cents(d) = d dollars in cents. `open`: its body is visible outside this module too.
    pub open spec fn cents(d: int) -> int {
        100 * d
    }

    // with_fee(c) = c cents plus a 30-cent fee. `closed`: its body is visible only in `fees`.
    pub closed spec fn with_fee(c: int) -> int {
        c + 30
    }

    // Inside `fees` the body is visible, so this lemma needs no proof steps.
    pub proof fn lemma_with_fee(c: int)
        ensures
            with_fee(c) == c + 30,
    {
    }
}

// ==== Part R ==================================================================================

// R1 · an `ensures` that calls a spec fn changes the GOAL: Verus unfolds a non-recursive open
// spec fn by itself, so the goal `r == unit_price(qty as int)` is the body with qty put in. Exec
// code cannot call a spec fn (it is spec code, never compiled), so it computes the same value
// itself, one branch per case. unit_price takes `int`: a machine integer is passed as `qty as int`.
fn r1_price(qty: u32) -> (r: u32)
    ensures
        r == unit_price(qty as int),
{
    // ? assert(unit_price(150) == 8);
    if qty >= 100 { return 8; }  // ◀ R1
    // ? assert(qty < 100);
    10
}

// R2 · `open` changes the CONTEXT outside the spec fn's module: there the body of an `open` spec
// fn is known, while a `closed` one is only a name. Facts about a closed spec fn come from a lemma
// of its module: calling it adds its `ensures` to the context. (Inside the module, and in a
// one-module file like the exercise, every spec fn's body is visible.)
fn r2_charge(c: u32) -> (r: u64)
    ensures
        r == fees::with_fee(c as int),
{
    // ? assert(fees::cents(2) == 200);
    // ? assert(fees::with_fee(0) == 30);
    proof { fees::lemma_with_fee(c as int); }  // ◀ R2
    c as u64 + 30
}

} // verus!
