/* Guide for M030 (Last occurrence).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M030_last_occurrence/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M030` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no key, no Option result).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, usize/u8/u32,
Vec and v@, overflow checks on exec arithmetic).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: every entry works on plain integers and Vecs.

// ==== Part R ==================================================================================

// R1 · `decreases e` on a `while` loop changes the GOAL LIST: every pass of the body must make e
// smaller and keep it >= 0. A loop that counts DOWN, `while i > 0 { i = i - 1; … }`, has the
// measure `decreases i`. (A `for` loop needs no decreases: its range ends by itself.)
fn r1_countdown(n: u32) -> (c: u32)
    ensures
        c == n,
{
    let mut i: u32 = n;
    let mut c: u32 = 0;
    while i > 0
        invariant
            c + i == n,
        decreases i,  // ◀ R1
    {
        // ? assert(i > 0);
        i = i - 1;
        c = c + 1;
    }
    // ? assert(i == 0);
    // ? let bad: u32 = i - 1;
    c
}

// R2 · exec subtraction on an unsigned type (usize, u32, …) adds an UNDERFLOW obligation to the
// GOAL LIST: `n - 1` needs n >= 1, or the result would be below 0. A test (`if n > 0`, a loop
// guard `while n > 0`, or a `requires`) before the subtraction puts n > 0 in the context. In
// spec code `n - 1` is on int and never underflows.
fn r2_pred(n: usize) -> (m: usize)
    requires
        n > 0,  // ◀ R2
    ensures
        m + 1 == n,
{
    // ? let bad: usize = n - 2;
    n - 1
}

// R3 · exec indexing `v[i]` (i: usize) adds a PRECONDITION to the GOAL LIST: i < v.len(). Spec
// indexing `v[j]` (in ensures, invariants, asserts) takes an int and has no such check. A loop
// that counts down from v.len() keeps `i <= v.len()` as an invariant: after `i = i - 1` under the
// guard i > 0, that gives i < v.len().
fn r3_any_big(v: &Vec<u8>) -> (b: bool) {
    let mut i: usize = v.len();
    let mut b: bool = false;
    while i > 0
        invariant
            i <= v.len(),  // ◀ R3
        decreases i,
    {
        i = i - 1;
        // ? assert(i < v.len());
        b = b || v[i] > 9;
    }
    b
}

// R4 · a backward scan keeps the invariant "everything already scanned is P", the SUFFIX from i
// on: `forall|j: int| i <= j < v.len() ==> P(v[j])`. It holds at i = v.len() (an empty range), and
// after the loop i == 0, so it covers all of v. In `i <= j` the usize i is widened to int.
fn r4_all_small(v: &Vec<u8>) -> (b: bool)
    ensures
        b == (forall|j: int| 0 <= j < v.len() ==> v[j] < 10),
{
    let mut i: usize = v.len();
    let mut b: bool = true;
    while i > 0
        invariant
            i <= v.len(),
            b == (forall|j: int| i <= j < v.len() ==> v[j] < 10),  // ◀ R4
        decreases i,
    {
        i = i - 1;
        // ? assert(b == (forall|j: int| i + 1 <= j < v.len() ==> v[j] < 10));
        b = b && v[i] < 10;
    }
    b
}

// R5 · `return e;` inside a loop changes the GOAL LIST: on that path the loop ends at once, so the
// postcondition is checked right there with what is known at that point (the invariant, the
// guard, the body's facts so far), and the invariant need not be shown for the next pass.
fn r5_first_big(v: &Vec<u32>) -> (k: usize)
    ensures
        k <= v.len(),
        forall|j: int| 0 <= j < k ==> v[j] <= 100,
        k < v.len() ==> v[k as int] > 100,
{
    for i in 0..v.len()
        invariant
            forall|j: int| 0 <= j < i ==> v[j] <= 100,
    {
        if v[i] > 100 {
            // ? assert(v[i as int] > 100);
            return i;  // ◀ R5
        }
    }
    v.len()
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4 + R5: the number of trailing zeros of v (how many entries at the end are
// 0). Scan backward from i = v.len(); decrement after the guard (R2) and read v[i] (R3); the
// suffix from i on is all zeros (R4); at the first nonzero entry, return at once (R5).
fn w1_trailing_zeros(v: &Vec<u8>) -> (r: usize)
    ensures
        r <= v.len(),
        forall|j: int| v.len() - r <= j < v.len() ==> v[j] == 0,
        r < v.len() ==> v[v.len() - r - 1] != 0,
{
    let mut i: usize = v.len();
    while i > 0
        invariant
            i <= v.len(),  // ◀ W1
            forall|j: int| i <= j < v.len() ==> v[j] == 0,  // ◀ W1
        decreases i,
    {
        i = i - 1;
        if v[i] != 0 {
            return v.len() - i - 1;
        }
    }
    v.len()
}

} // verus!
