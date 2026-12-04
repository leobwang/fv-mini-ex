/* Guide for E092 (Generic min through Ord::cmp).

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
  - From a terminal: `tools/check-file verus/easy/E092_generic_min_via_ord/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E092` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Verus basics (fn, requires/ensures, Copy), E006 (match), E033 (generics <T: Copy>),
E063 (exec == on an enum means nothing without Structural).
*/
use vstd::prelude::*;
use vstd::std_specs::cmp::OrdSpec;
use core::cmp::Ordering;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: every entry is a function generic over any T: Ord + Copy. The use line for OrdSpec above
// is what makes T::obeys_cmp_spec() and x.cmp_spec(&y) resolve; without it they are compile
// errors ("no method named `cmp_spec` found").

// ==== Part R ==================================================================================

// R1 · `requires T::obeys_cmp_spec()` with the call `x.cmp(&y)` changes the CONTEXT: vstd's
// contract for cmp is `T::obeys_cmp_spec() ==> r == x.cmp_spec(&y)`, so with the requires the
// result of the exec call is the spec value x.cmp_spec(&y); without it the result is unknown.
// Nothing else about cmp_spec is known for a generic T: no laws such as "Less one way is Greater
// the other way". For u64 (and the other integers) vstd defines obeys_cmp_spec() as true and
// cmp_spec by `<` and `>`, so both are computed.
fn r1_compare<T: Ord + Copy>(x: T, y: T) -> (o: Ordering)
    requires
        T::obeys_cmp_spec(),  // ◀ R1
    ensures
        o == x.cmp_spec(&y),
{
    // ? assert(x.cmp_spec(&y) == Ordering::Less ==> y.cmp_spec(&x) == Ordering::Greater);
    // ? assert(u64::obeys_cmp_spec() && 3u64.cmp_spec(&5u64) == Ordering::Less);
    x.cmp(&y)
}

// R2 · `match x.cmp(&y) { Ordering::Less => …, _ => … }` changes the CONTEXT: each arm knows the
// variant it matched, and a `_` arm knows that no earlier arm matched. With R1 that is a fact
// about x.cmp_spec(&y). Testing the Ordering with exec `==` instead gives nothing (Ordering's
// exec == has no spec), and neither does `x < y`, which vstd ties to partial_cmp_spec, not to
// cmp_spec.
fn r2_below<T: Ord + Copy>(x: T, y: T) -> (b: bool)
    requires
        T::obeys_cmp_spec(),
    ensures
        b == (x.cmp_spec(&y) == Ordering::Less),
{
    // ? if x.cmp(&y) == Ordering::Less { return true; }
    // ? if x < y { return true; }
    match x.cmp(&y) {
        Ordering::Less => true,  // ◀ R2
        _ => {
            // ? assert(x.cmp_spec(&y) != Ordering::Less);
            false
        },
    }
}

} // verus!
