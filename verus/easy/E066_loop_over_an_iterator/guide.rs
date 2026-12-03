/* Guide for E066 (Loop over an iterator).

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
  - From a terminal: `tools/check-file verus/easy/E066_loop_over_an_iterator/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E066` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no bound k, no "all below").
Assumed: Verus basics (fn, ensures, for loops over 0..n with invariants, early return, Vec and
v@), and E013 (All below a bound).
The exercise bans `len`, and so does this file outside comments: the `ensures` below say "every
element of v" with v@.contains(x) instead of an index range up to the length.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec fns: the entries scan plain `&Vec<u64>` values.

// ==== Part R ==================================================================================

// R1 · `for x in it: v.iter()` with `invariant J` changes the GOAL LIST like a `for i in 0..n`
// loop: J before the first pass, J kept by one pass, and the code after the loop from J at the
// end. There is no exec index variable: the position is the GHOST value `it.index@` (an int,
// usable in proof code only), the number of elements visited before x. In the body the verifier
// knows it.index@ < v@.len() and *x == v@[it.index@ as int]; after the loop J holds with
// it.index@ at the end of v. So J is written in terms of it.index@, where E013 wrote i. The
// wrapper `it` has fields index, snapshot, iter and history; older tutorials' `pos` is gone.
fn r1_no_zero(v: &Vec<u64>) -> (r: bool)
    ensures
        r == !v@.contains(0u64),
{
    for x in it: v.iter()
        invariant
            forall|j: int| 0 <= j < it.index@ ==> v@[j] != 0,  // ◀ R1
    {
        // ? assert(*x == v@[it.index@ as int]);
        // ? assert(it.index@ < v@.len());
        // ? let i: usize = it.index@;
        // ? assert(it.pos == 0);
        if *x == 0 {
            return false;
        }
        // ? assert(v@[it.index@ as int] != 0);
    }
    true
}

// ==== Part W ==================================================================================

// W1 · R1 with a variable the loop changes: a running maximum m. The invariant ties m to the
// visited part (every element before it.index@ is at most m), and the body keeps it by raising m
// when *x is larger. After the loop the invariant covers all of v.
fn w1_max(v: &Vec<u64>) -> (m: u64)
    ensures
        forall|x: u64| v@.contains(x) ==> x <= m,
{
    let mut m: u64 = 0;
    for x in it: v.iter()
        invariant
            forall|j: int| 0 <= j < it.index@ ==> v@[j] <= m,  // ◀ W1
    {
        if *x > m {
            m = *x;  // ◀ W1
        }
    }
    // ? assert(forall|j: int| 0 <= j < v@.len() ==> v@[j] <= m);
    m
}

} // verus!
