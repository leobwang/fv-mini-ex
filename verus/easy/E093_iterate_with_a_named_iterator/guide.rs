/* Guide for E093 (Loop over v.iter() with its ghost index).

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
  - From a terminal: `tools/check-file verus/easy/E093_iterate_with_a_named_iterator/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E093` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Verus basics (fn, requires/ensures, u64, Vec and v@) and E013's loop over 0..v.len()
with a "scanned so far" invariant.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec fns: the entries work on plain `&Vec<u64>` and `u64` values.

// ==== Part R ==================================================================================

// R1 · `for x in it: v.iter()` changes the CONTEXT in the loop body. `x` is a reference `&u64`
// to the current element, and `it` names the iterator so that spec code can talk about it. Its
// ghost field `it.index@` (an `int`, spec code only) is the position of the current element: in
// the body `*x == v@[it.index@]` and `0 <= it.index@ < v.len()` are known. Elements from
// earlier passes are forgotten unless an invariant keeps them (R2). `it` exists only inside
// the loop, its header and its invariant.
fn r1_has_seven(v: &Vec<u64>) -> (b: bool)
    ensures
        b ==> exists|i: int| 0 <= i < v.len() && v[i] == 7,
{
    for x in it: v.iter() {
        // ? assert(*x == v@[it.index@]);
        // ? assert(it.index@ < v.len());
        // ? assert(*x == v[0]);
        // ? assert(forall|j: int| 0 <= j < it.index@ ==> v[j] != 7);
        if *x == 7 {
            return true;
        }
    }
    false
}

// R2 · an `invariant` stated through `it.index@` changes the GOAL LIST, exactly as R2 of E013
// does with `i`: "every element scanned so far is fine" is
// `forall|j: int| 0 <= j < it.index@ ==> P(v[j])`. It holds at the start (it.index@ == 0), one
// pass extends it from it.index@ to it.index@ + 1, and after the loop it holds with it.index@
// replaced by v.len(), which is the forall over all of v.
fn r2_max(v: &Vec<u64>) -> (m: u64)
    ensures
        forall|k: int| 0 <= k < v.len() ==> v[k] <= m,
{
    let mut m: u64 = 0;
    for x in it: v.iter()
        invariant
            forall|j: int| 0 <= j < it.index@ ==> v[j] <= m,  // ◀ R2
    {
        // ? assert(forall|j: int| 0 <= j < it.index@ + 1 ==> v[j] <= m);
        if *x > m {
            m = *x;
        }
    }
    // ? assert(forall|j: int| 0 <= j < v.len() ==> v[j] <= m);
    m
}

// R3 · `return e;` inside a `for x in it` loop changes the GOAL LIST, as inside a `for i` loop:
// the postcondition is a goal right there, proved from the invariant, R1's facts about `*x` and
// the `if` condition; the invariant for the next pass is not needed on that path.
fn r3_capped(v: &Vec<u64>) -> (t: u64)
    ensures
        t <= 1000,
{
    let mut t: u64 = 0;
    for x in it: v.iter()
        invariant
            t <= 1000,
    {
        if *x > 1000 - t {
            return t;  // ◀ R3
        }
        t = t + *x;
    }
    t
}

} // verus!
