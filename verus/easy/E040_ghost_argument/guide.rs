/* Guide for E040 (Ghost argument).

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
  - From a terminal: `tools/check-file verus/easy/E040_ghost_argument/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E040` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (no powers of two).
Assumed: Verus basics (exec fn, requires/ensures, u64, spec fn, nat, assert).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// rep(n) = the number written with n ones: rep(0) == 0, rep(1) == 1, rep(2) == 11, rep(3) == 111.
// Appending a digit 1 is "times ten, plus one", so rep(n + 1) == 10 * rep(n) + 1.
pub open spec fn rep(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { 10 * rep((n - 1) as nat) + 1 }
}

// ==== Part R ==================================================================================

// R1 · a ghost parameter `Ghost(n): Ghost<nat>` changes the CONTEXT of the function: n is a spec
// value, usable in requires, ensures and assert, and erased when the code runs. Exec code cannot
// read it ("cannot access spec-mode place in executable context"), so the body computes from x
// alone. What ties the runtime x to the ghost n is a requires such as x == rep(n): it is the only
// thing that links x to n.
fn r1_append_one(x: u64, Ghost(n): Ghost<nat>) -> (r: u64)
    requires
        x == rep(n),  // ◀ R1
        x <= 1000,
    ensures
        r == rep(n + 1),
{
    // ? assert(10 * x + 1 == rep(n + 1));
    10 * x + 1
}

// R2 · a call `f(x, Ghost(e))` changes the GOAL LIST at the call: f's requires, with its ghost
// parameter replaced by e, become goals here, and afterwards f's ensures with e are known. The
// argument e inside Ghost(..) is spec code: any spec expression of the parameter's type, such as
// a + b. Pick e so that the requires hold for the value you pass.
fn r2_pass(x: u64, Ghost(a): Ghost<nat>, Ghost(b): Ghost<nat>) -> (r: u64)
    requires
        x == rep(a + b),
        x <= 1000,
    ensures
        r == rep(a + b + 1),
{
    let mut r = x;
    r = r1_append_one(r, Ghost(a + b));  // ◀ R2
    // ? assert(r == rep(a + b + 1));
    // ? let bad = r1_append_one(x, Ghost(a));
    r
}

} // verus!
