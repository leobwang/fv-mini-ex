/* Guide for E013 (All below a bound).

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
  - From a terminal: `tools/check-file verus/easy/E013_all_below_a_bound/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E013` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u64, Vec and v[i]).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec fns: the entries work on plain `&Vec<u64>` and `u64` values.

// ==== Part R ==================================================================================

// R1 · `forall|i: int| 0 <= i < v.len() ==> P(v[i])` is a spec formula: "P holds at every index
// of v". `i` ranges over the mathematical integers, so the range `0 <= i < v.len()` is part of the
// formula; in spec code `v[i]` takes that `int` index. As a `requires` it changes the CONTEXT: the
// verifier may use P at any index it can show is in range.
fn r1_forall(v: &Vec<u64>) -> (r: u64)
    requires
        v.len() >= 2,
        forall|i: int| 0 <= i < v.len() ==> v[i] < 100,  // ◀ R1
    ensures
        r < 200,
{
    // ? assert(v[1] < 100);
    // ? assert(v[2] < 100);
    // ? assert(forall|i: int| 0 <= i < v.len() ==> v[i] < 200);
    v[0] + v[1]
}

// R2 · a `for` loop whose invariant is "every index scanned so far is fine",
// `forall|j: int| 0 <= j < i ==> P(j)`, changes the GOAL LIST: the invariant holds at i = 0 (the
// range is empty), one pass extends it from i to i + 1, and after the loop it holds at
// i = v.len(), which is the forall over all of v. The `for i in 0..v.len()` loop adds the rest
// by itself: the range 0 <= i < v.len() inside the body (no `i <= v.len()` invariant to write),
// the invariant at i = v.len() after the loop, and the termination argument (no `decreases`).
fn r2_max(v: &Vec<u64>) -> (m: u64)
    ensures
        forall|k: int| 0 <= k < v.len() ==> v[k] <= m,
{
    let mut m: u64 = 0;
    for i in 0..v.len()
        invariant
            forall|j: int| 0 <= j < i ==> v[j] <= m,  // ◀ R2
    {
        // ? assert(i < v.len());
        // ? assert(forall|j: int| 0 <= j < i + 1 ==> v[j] <= m);
        if v[i] > m {
            m = v[i];
        }
    }
    // ? assert(forall|j: int| 0 <= j < v.len() ==> v[j] <= m);
    m
}

// R3 · `return e;` inside a loop body changes the GOAL LIST: it leaves the loop and the function,
// so the postcondition becomes a goal right there, proved from what is known at that point (the
// invariant, the range of i, the `if` condition). The rest of the pass, and the invariant for
// i + 1, need not hold on that path.
fn r3_capped(v: &Vec<u64>) -> (t: u64)
    ensures
        t <= 1000,
{
    let mut t: u64 = 0;
    for i in 0..v.len()
        invariant
            t <= 1000,
    {
        if v[i] > 1000 - t {
            // ? assert(t <= 1000);
            return t;  // ◀ R3
        }
        t = t + v[i];
    }
    t
}

} // verus!
