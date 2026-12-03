/* Guide for M042 (Binary search).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M042_binary_search/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M042` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Vec search, no key).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64/usize, Vec and
v@, Option and match, spec fn, proof fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec functions of its own: the entries work on plain Vecs and numbers. "Sorted" is written
// out as a forall over pairs, the way the exercise writes it.

// ==== Part R ==================================================================================

// R1 · `decreases e` on a `while` loop changes the GOAL LIST: every pass must make e smaller and
// keep it >= 0, so the loop ends. A `while` loop without one is rejected before any proof starts.
// The measure may shrink by different amounts on different passes (here x halves).
fn r1_halve(n: u64) -> (steps: u64)
    ensures
        steps <= n,
{
    let mut x: u64 = n;
    let mut steps: u64 = 0;
    while x > 0
        invariant
            steps + x <= n,
        decreases x,  // ◀ R1
    {
        x = x / 2;
        steps = steps + 1;
    }
    // ? assert(x == 0);
    steps
}

// R2 · a WINDOW [lo, hi) with "ruled out" regions changes the GOAL LIST. The invariant says where
// the window lies (lo <= hi <= v.len(), so v[lo] and v[hi - 1] are valid indices while lo < hi)
// and what is known outside it: every index left of lo and every index from hi on has been ruled
// out. When the loop stops, lo == hi: the two regions together cover all of v, which is the "not
// found" postcondition. Here the window shrinks from both ends, one element at a time.
fn r2_find_odd(v: &Vec<u64>) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => i < v.len() && v[i as int] % 2 == 1,
            None => forall|i: int| 0 <= i < v.len() ==> v[i] % 2 == 0,
        },
{
    let mut lo: usize = 0;
    let mut hi: usize = v.len();
    while lo < hi
        invariant
            lo <= hi <= v.len(),  // ◀ R2
            forall|i: int| 0 <= i < lo ==> v[i] % 2 == 0,  // ◀ R2
            forall|i: int| hi <= i < v.len() ==> v[i] % 2 == 0,  // ◀ R2
        decreases hi - lo,
    {
        if v[lo] % 2 == 1 {
            return Some(lo);
        }
        lo = lo + 1;
        if lo < hi {
            if v[hi - 1] % 2 == 1 {
                return Some(hi - 1);
            }
            hi = hi - 1;
        }
    }
    // ? assert(lo == hi);
    None
}

// R3 · a quantified `requires` restated in the invariant changes the CONTEXT inside the loop.
// Loops do not see the function's `requires` (loop isolation), and sortedness is the fact that
// carries ONE comparison to a whole range: from v[i + 1] < key and v[i] <= v[i + 1] it gets
// v[i] < key without reading v[i]. Here the loop skips two entries per pass on a sorted Vec.
fn r3_skip_pairs(v: &Vec<u64>, key: u64) -> (r: usize)
    requires
        forall|a: int, b: int| 0 <= a < b < v.len() ==> v[a] <= v[b],
    ensures
        r <= v.len(),
        forall|k: int| 0 <= k < r ==> v[k] < key,
{
    let mut i: usize = 0;
    while v.len() - i >= 2 && v[i + 1] < key
        invariant
            i <= v.len(),
            forall|a: int, b: int| 0 <= a < b < v.len() ==> v[a] <= v[b],  // ◀ R3
            forall|k: int| 0 <= k < i ==> v[k] < key,
        decreases v.len() - i,
    {
        // ? assert(v[i as int] < key);
        // ? assert(v[i + 2] < key);
        i = i + 2;
    }
    i
}

// R4 · the midpoint `lo + (hi - lo) / 2` changes the GOAL: exec `lo + hi` on usize must stay below
// 2^64 (or 2^32), which nothing guarantees. `hi - lo` needs lo <= hi, and the midpoint lies in
// [lo, hi) only when the window is not empty: lo < hi (in a loop, the guard gives it).
fn r4_middle(v: &Vec<u64>, lo: usize, hi: usize) -> (x: u64)
    requires
        lo < hi,  // ◀ R4
        hi <= v.len(),
    ensures
        exists|k: int| lo <= k < hi && x == v[k],
{
    // ? let bad = (lo + hi) / 2;
    let mid = lo + (hi - lo) / 2;
    // ? assert(lo <= mid < hi);
    v[mid]
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R4: the smallest x with 3 * x >= t (t <= 3 * n), found by bisection on a window.
//   The answer lies in [lo, hi]: 3 * hi >= t says hi is big enough, and lo == 0 || 3 * (lo - 1) < t
//   says everything left of lo is too small (R2). Each pass halves the window at the midpoint (R4),
//   keeping hi or moving lo past mid, so hi - lo shrinks (R1). At lo == hi the two facts meet.
fn w1_ceil_third(n: u32, t: u64) -> (x: u32)
    requires
        t <= 3 * n,
    ensures
        3 * x >= t,
        x == 0 || 3 * (x - 1) < t,
{
    let mut lo: u32 = 0;
    let mut hi: u32 = n;
    while lo < hi
        invariant
            3 * hi >= t,  // ◀ W1
            lo == 0 || 3 * (lo - 1) < t,  // ◀ W1
        decreases hi - lo,  // ◀ W1
    {
        let mid = lo + (hi - lo) / 2;
        if 3 * (mid as u64) >= t {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

} // verus!
