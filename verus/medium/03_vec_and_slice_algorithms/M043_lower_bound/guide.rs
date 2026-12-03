/* Guide for M043 (Lower bound in a sorted slice).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M043_lower_bound/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M043` runs every experiment and prints what it says.
  - `tools/guide_sync.py --verify FILE` (or `--folder PATH`) verifies a scratch copy;
    tools/check-file rejects copies. Otherwise the SKELETON's checkpoint experiments edit
    problem.rs in place: undo them afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no slice of u64, no key, no
sorted).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases,
u32/u64/usize, Vec and v@, spec fn), and M042's window [lo, hi).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// latched(t): t is an alarm log, one flag per tick. Once the alarm is on it stays on: an on flag
// at tick i means every later flag is on too. So the log is some offs followed by some ons.
pub open spec fn latched(t: Seq<bool>) -> bool {
    forall|i: int, j: int| 0 <= i < j < t.len() && t[i] ==> t[j]
}

// fits(x, t): x crates of 3 hold t items. Once x is big enough, every larger x is too.
pub open spec fn fits(x: int, t: int) -> bool {
    3 * x >= t
}

// ==== Part R ==================================================================================

// R1 · a slice parameter `s: &[bool]` and a read `s[i]` change the GOAL, then the CONTEXT. The
// read adds the goal i < s.len() ("index in bounds"); afterwards the value read is s@[i]. In spec
// code `s.len()` is s@.len() and `s[k]` (k: int) is s@[k], so a usize index is written `i as int`.
fn r1_read(s: &[bool], i: usize) -> (b: bool)
    requires
        i < s.len(),  // ◀ R1
    ensures
        b == s@[i as int],
{
    // ? assert(s@.len() == s.len());
    // ? let c = s[i + 1];
    s[i]
}

// R2 · a named predicate in `requires`, here latched(s@), changes the CONTEXT at the start of the
// function only. Inside a loop it is NOT known (loop isolation): restate it in the invariant. A
// non-recursive spec fn needs no unfolding step: wherever latched(s@) is known, its forall is.
// Here the loop skips two flags per pass: !s[i + 1] gives !s[i] by latched, without reading s[i].
fn r2_skip_pairs(s: &[bool]) -> (r: usize)
    requires
        latched(s@),
    ensures
        r <= s.len(),
        forall|k: int| 0 <= k < r ==> !s[k],
{
    let mut i: usize = 0;
    while s.len() - i >= 2 && !s[i + 1]
        invariant
            i <= s.len(),
            latched(s@),  // ◀ R2
            forall|k: int| 0 <= k < i ==> !s[k],
        decreases s.len() - i,
    {
        // ? assert(!s[i as int]);
        // ? assert(!s[i + 2]);
        i = i + 2;
    }
    i
}

// R3 · a PARTITION POINT changes the GOAL LIST: a window [lo, hi) of indices not decided yet, with
// two decided regions, everything left of lo on one side of the split and everything from hi on
// on the other. There is no early exit: every pass decides at least one index, and when lo == hi
// the two regions meet, so lo is THE split, pinned from both sides. Here the window shrinks by one
// index per pass: an off flag at lo joins the left region; an on flag at lo means (by latched)
// that the flag at hi - 1 is on, and that one joins the right region.
fn r3_switch_on(s: &[bool]) -> (r: usize)
    requires
        latched(s@),
    ensures
        r <= s.len(),
        forall|k: int| 0 <= k < r ==> !s[k],
        forall|k: int| r <= k < s.len() ==> s[k],
{
    let mut lo: usize = 0;
    let mut hi: usize = s.len();
    while lo < hi
        invariant
            lo <= hi <= s.len(),
            latched(s@),
            forall|k: int| 0 <= k < lo ==> !s[k],  // ◀ R3
            forall|k: int| hi <= k < s.len() ==> s[k],  // ◀ R3
        decreases hi - lo,
    {
        if s[lo] {
            hi = hi - 1;
        } else {
            lo = lo + 1;
        }
    }
    // ? assert(lo == hi);
    lo
}

// R4 · the midpoint `lo + (hi - lo) / 2` changes the GOAL: exec `lo + hi` on usize must stay below
// 2^64 (or 2^32), which nothing guarantees. `hi - lo` needs lo <= hi, and the midpoint lies in
// [lo, hi) only when the window is not empty: lo < hi (in a loop, the guard gives it).
fn r4_middle(s: &[bool], lo: usize, hi: usize) -> (b: bool)
    requires
        lo < hi,  // ◀ R4
        hi <= s.len(),
    ensures
        exists|k: int| lo <= k < hi && b == s[k],
{
    // ? let bad = (lo + hi) / 2;
    let mid = lo + (hi - lo) / 2;
    // ? assert(lo <= mid < hi);
    s[mid]
}

// R5 · `decreases hi - lo` on a halving window changes the GOAL LIST: every pass must make hi - lo
// smaller. `hi = mid` does, because mid < hi; `lo = mid + 1` does, because mid >= lo. `lo = mid`
// does not: on a window of one index, mid == lo and nothing moves.
fn r5_halve(a: usize, b: usize) -> (r: usize)
    requires
        a <= b,
    ensures
        a <= r <= b,
{
    let mut lo: usize = a;
    let mut hi: usize = b;
    while lo < hi
        invariant
            a <= lo <= hi <= b,
        decreases hi - lo,  // ◀ R5
    {
        let mid = lo + (hi - lo) / 2;
        if mid % 3 == 0 {
            lo = mid + 1;
            // ? lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

// ==== Part W ==================================================================================

// W1 · R3 + R4 + R5: the fewest crates x in [0, n) that fit t items, by bisection, as a partition
// point of 0..n: every x left of r does not fit, every x from r on fits (r == n: none of 0..n
// fits). The window halves at its midpoint (R4); a fitting mid joins the right region (hi = mid),
// a non-fitting one moves lo past it (R5). No sortedness is needed: 3 * x grows with x by itself.
fn w1_fewest_crates(n: u32, t: u64) -> (r: u32)
    ensures
        r <= n,
        forall|x: int| 0 <= x < r ==> !fits(x, t as int),
        forall|x: int| r <= x < n ==> fits(x, t as int),
{
    let mut lo: u32 = 0;
    let mut hi: u32 = n;
    while lo < hi
        invariant
            lo <= hi <= n,
            forall|x: int| 0 <= x < lo ==> !fits(x, t as int),  // ◀ W1
            forall|x: int| hi <= x < n ==> fits(x, t as int),  // ◀ W1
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
