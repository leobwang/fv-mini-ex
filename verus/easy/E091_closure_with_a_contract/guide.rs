/* Guide for E091 (Closure with a contract).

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
  - From a terminal: `tools/check-file verus/easy/E091_closure_with_a_contract/guide.rs` verifies
    the file as it stands; `tools/guide_sync.py -v verus E091` runs every experiment and prints
    what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no tax, no u64 apply).
Assumed: Verus basics (fn, requires/ensures, u32/u64, assert, forall) and the overflow check on
every exec `+` and `*`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// run(f, a) calls the closure f once on a, for quantities in lots (u32). Its contract mentions f
// only through f's own contract: it needs f.requires((a,)), "f may be called on a", and gives
// f.ensures((a,), b), "b is a result f may return on a". `(a,)` is the one-element tuple of
// arguments (the comma makes it a tuple). So everything a caller learns about b comes from the
// contract of the closure it passes.
fn run<F: Fn(u32) -> u32>(f: F, a: u32) -> (b: u32)
    requires
        f.requires((a,)),
    ensures
        f.ensures((a,), b),
{
    f(a)
}

// ==== Part R ==================================================================================

// R1 · a closure literal's `ensures` changes the CONTEXT of the code that uses the closure. For
// `let g = |y: T| -> (z: U) ensures Q { … };`, the fact "every result of g on y satisfies Q" is
// known: g.ensures((y,), z) implies Q. So after run(g, a), Q holds of the result at y = a. Verus
// also proves Q of the closure's body, like a fn's postcondition. Without `ensures`, g.ensures says
// nothing, and nothing is known about the result.
fn r1_double(a: u32) -> (b: u32)
    requires
        a <= 1000,
    ensures
        b == 2 * a,
{
    let dbl = |y: u32| -> (z: u32)
        requires y <= 1000,
        ensures z == 2 * y,  // ◀ R1
    {
        2 * y
    };
    // ? assert(forall|z: u32| dbl.ensures((a,), z) ==> z == 2 * a);
    run(dbl, a)
}

// R2 · a closure literal's `requires` changes the GOAL LIST twice. Inside the closure's body it is
// known, so `3 * y` has no overflow when y <= 1000. At every use it becomes a goal: g.requires((y,))
// is exactly that clause, so run(g, a) must show it at y = a, here from r2_triple's own `requires`.
// Without a `requires` on the closure, g.requires holds for every argument, and the body must be
// safe for every y.
fn r2_triple(a: u32) -> (b: u32)
    requires
        a <= 1000,  // ◀ R2
    ensures
        b == 3 * a,
{
    let tri = |y: u32| -> (z: u32)
        requires y <= 1000,  // ◀ R2
        ensures z == 3 * y,
    {
        3 * y
    };
    // ? assert(tri.requires((a,)));
    // ? assert(tri.requires((5000u32,)));
    // ? let bad = run(tri, 5000);
    run(tri, a)
}

// ==== Part W ==================================================================================

// W1 · R2 + R1 in the skeleton's order, with the closure literal written straight into the
// argument list: a flat fee of 50 cents on a price of at most 1_000_000 cents. Its `requires`
// keeps `y + 50` in range and is what the call must show (R2); its `ensures` names the result in
// the words of w1_add_fee's own `ensures`, with y for a (R1).
fn w1_add_fee(a: u32) -> (b: u32)
    requires
        a <= 1_000_000,
    ensures
        b == a + 50,
{
    run(
        |y: u32| -> (z: u32)
            requires y <= 1_000_000,  // ◀ W1
            ensures z == y + 50,  // ◀ W1
        {
            y + 50
        },
        a,
    )
}

} // verus!
