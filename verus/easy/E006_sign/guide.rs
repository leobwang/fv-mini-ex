/* Guide for E006 (Sign).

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
  - From a terminal: `tools/check-file verus/easy/E006_sign/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E006` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (no sign of x).
Assumed: Verus basics (exec fn, requires/ensures, u8/u32/i64, assert, if/else).
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · `match` on an integer, with a literal arm `10 => …`, a guarded arm `y if y < 10 => …` and a
// wildcard arm `_ => …`, changes the CONTEXT of each arm. Arms are tried top to bottom: inside an
// arm the verifier knows that its pattern (and guard) matched and that every EARLIER arm did not.
// So the wildcard arm knows x != 10 and !(x < 10), that is x > 10. A binding `y` is x itself.
fn r1_dist_to_ten(x: u8) -> (r: u8)
    ensures
        r == (if x >= 10 { x - 10 } else { 10 - x }),
{
    match x {
        10 => {
            // ? assert(x == 10);
            0
        },
        y if y < 10 => 10 - y,  // ◀ R1
        _ => {
            // ? assert(x > 10);
            x - 10
        },
    }
}

// R2 · `P ==> Q` (implication, spec code only) in `ensures` changes the CONTEXT of every caller: after
// the call it knows `P ==> Q`, so it gets Q exactly where it can show P. Inside the function the
// clause is a goal only where P holds: in the `_` arm x % 2 == 0 is false, so the first clause holds
// by itself. `==>` binds looser than `&&` and `||`: `A && B ==> C` means `(A && B) ==> C`.
fn r2_half_if_even(x: u32) -> (r: u32)
    ensures
        x % 2 == 0 ==> r == x / 2,  // ◀ R2
        x % 2 == 1 ==> r == x,
{
    match x % 2 {
        0 => x / 2,
        _ => {
            // ? assert(x % 2 == 1);
            x
        },
    }
}

fn r2_caller(n: u32) {
    let a = r2_half_if_even(8);
    assert(a == 4);
    let b = r2_half_if_even(n);
    // ? assert(b == n / 2);
    if n % 2 == 0 {
        // ? assert(b * 2 == n);
    }
    // ? assert(n % 2 == 0 && n > 0 ==> n >= 2);
}

} // verus!
