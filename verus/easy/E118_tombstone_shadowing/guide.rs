/* Guide for E118 (A tombstone hides the older value).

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
  - From a terminal: `tools/check-file verus/easy/E118_tombstone_shadowing/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E118` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no LSM levels, no Entry).
Assumed: Verus basics (fn, requires/ensures, enums and match, Option, u32, spec code, if/return).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// An overlay file system stacks a writable upper layer over a read-only lower one. For one file
// name, the upper layer holds nothing (None), a file of some size (Some(Upper::File(size))), or a
// whiteout (Some(Upper::Whiteout)): a mark that the name was deleted in the upper layer, which
// hides any file of that name in the lower layer.
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Structural)]  // ◀ R3
enum Upper {
    File(u32),
    Whiteout,
}

// ==== Part R ==================================================================================

// R1 · `match` on an Option of an enum with a payload changes the CONTEXT in each arm. Patterns
// nest: in the arm `Some(Upper::File(s)) =>`, u == Some(Upper::File(s)) is known, with s bound to
// the payload. A catch-all arm `_ =>` knows only that the earlier arms did not match, so here it
// covers None AND Some(Upper::Whiteout). In ensures, `u matches Some(Upper::File(s)) ==> P(s)`
// tests the shape and binds s for P; `u is None` tests the variant only.
fn r1_size(u: Option<Upper>) -> (n: u32)
    ensures
        u matches Some(Upper::File(s)) ==> n == s,
        u is None ==> n == 0,
{
    match u {
        Some(Upper::File(s)) => s,  // ◀ R1
        _ => {
            // ? assert(u is None);
            // ? assert(u is None || u == Some(Upper::Whiteout));
            0
        },
    }
}

// R2 · an ensures made of shape tests (`u matches …`, `u == Some(Upper::Whiteout)`, `u is None`,
// each followed by `==>`) changes the GOAL LIST: one goal per clause, and a clause says something
// only about inputs that pass its test. So each case must be handled on its own: a case that
// falls into another arm fails exactly the clause for its shape. An arm for the constant variant,
// placed before the catch-all, keeps it from falling through.
fn r2_size_or(u: Option<Upper>, d: u32) -> (n: u32)
    ensures
        u matches Some(Upper::File(s)) ==> n == s,
        u == Some(Upper::Whiteout) ==> n == 0,
        u is None ==> n == d,
{
    match u {
        Some(Upper::File(s)) => s,
        Some(Upper::Whiteout) => 0,  // ◀ R2
        _ => d,
    }
}

// R3 · `#[derive(Structural)]` (with PartialEq, Eq) changes the CONTEXT after an exec `==` on the
// type, and on an Option of it: the bool returned is the spec `==` (same variant, equal payloads).
// Without Structural the exec `==` runs PartialEq code the verifier knows nothing about. A second
// derive line adds to the first, which is why the step can be toggled on its own (top of file).
fn r3_is_whiteout(u: Option<Upper>) -> (b: bool)
    ensures
        b == (u == Some(Upper::Whiteout)),
{
    u == Some(Upper::Whiteout)
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: look a name up through the overlay. The upper layer is newer and decides
// when it has an entry: a file gives its size, a whiteout gives None and the lower layer is not
// consulted. Only when the upper layer has nothing is the lower layer's answer returned. Here the
// whiteout is tested first with an exec `==` (R3), then a match handles the rest (R1).
fn w1_lookup(upper: Option<Upper>, lower: Option<u32>) -> (r: Option<u32>)
    ensures
        upper matches Some(Upper::File(s)) ==> r == Some(s),
        upper == Some(Upper::Whiteout) ==> r is None,
        upper is None ==> r == lower,
{
    if upper == Some(Upper::Whiteout) {
        return None;  // ◀ W1
    }
    match upper {
        Some(Upper::File(s)) => Some(s),
        _ => {
            // ? assert(upper is None);
            lower
        },
    }
}

} // verus!
