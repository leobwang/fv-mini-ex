/* Guide for H014 (Two-sum on a sorted Vec).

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
  - From a terminal: `tools/check-file verus/hard/03_vec_and_slice_algorithms/H014_two_sum_sorted/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H014` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no pair sums, no target).
Assumed: Verus basics (fn, requires/ensures, while loops and `for i in 0..n` loops with invariants,
u64/usize, Vec and v@, spec fn, proof fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// rising(s): s is strictly increasing. A quantifier over TWO indices; its trigger is the pair of
// terms s[i] and s[j] (a multi-trigger): an instance is used only when both terms are around.
pub open spec fn rising(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]
}

// ? pub open spec fn rising1(s: Seq<u64>) -> bool { forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] < s[j] }

// ==== Part R ==================================================================================

// R1 · exec `n - 1` on usize adds an UNDERFLOW goal to the GOAL LIST: it must not go below 0. For
// `v.len() - 1` that means the empty Vec is handled first, by an early return.
fn r1_last(v: &Vec<u64>) -> (r: u64)
    ensures
        v.len() > 0 ==> r == v[v.len() - 1],
{
    if v.len() == 0 {
        return 0;  // ◀ R1
    }
    // ? assert(v.len() >= 1);
    let k: usize = v.len() - 1;
    v[k]
}

// R2 · two pointers: `while lo < hi` with `invariant lo <= hi < n` and `decreases hi - lo` change the
// GOAL LIST. The invariant keeps both pointers valid indices; after the loop it and the negated
// guard give lo == hi. A `while` loop must say why it stops: `decreases hi - lo` asks that every
// pass shrinks the gap (moving either pointer inward does).
fn r2_meet(n: usize) -> (m: usize)
    requires
        n > 0,
    ensures
        m < n,
{
    let mut lo: usize = 0;
    let mut hi: usize = n - 1;
    while lo < hi
        invariant
            lo <= hi < n,  // ◀ R2
        decreases hi - lo,  // ◀ R2
    {
        if lo % 2 == 0 {
            lo = lo + 1;
        } else {
            hi = hi - 1;
        }
    }
    // ? assert(lo == hi);
    lo
}

// R3 · `a + b` on u64 may overflow, so a sum is compared to t without computing it: first rule out
// b > t, then `t - b` cannot underflow, and `a <= t - b` means a + b <= t. Each exec `-` adds an
// underflow goal to the GOAL LIST; the earlier branch discharges it.
fn r3_fits(a: u64, b: u64, t: u64) -> (r: bool)
    ensures
        r == (a + b <= t),
{
    // ? let bad: u64 = a + b;
    if b > t {
        return false;  // ◀ R3
    }
    a <= t - b
}

// R4 · a result `Option<(usize, usize)>` with `match r { Some((i, j)) => …, None => … }` in the
// ensures changes the GOAL LIST: a `return Some((i, j))` must prove the Some arm at that (i, j), the
// final `None` the None arm. An early `return` inside a loop leaves the loop: the invariant is not
// needed after it, and the pass that falls through knows the `if` was false. (Below, `i` is the
// loop variable of a `for` loop; its invariant holds at the top of each pass.)
fn r4_adjacent_equal(v: &Vec<u64>) -> (r: Option<(usize, usize)>)
    ensures
        match r {
            Some((i, j)) => j == i + 1 && j < v.len() && v[i as int] == v[j as int],
            None => forall|k: int| 0 <= k && k + 1 < v.len() ==> #[trigger] v[k] != v[k + 1],
        },
{
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < i && k + 1 < v.len() ==> #[trigger] v[k] != v[k + 1],
    {
        if i + 1 < v.len() && v[i] == v[i + 1] {
            return Some((i, i + 1));  // ◀ R4
        }
        // ? assert(i + 1 < v.len() ==> v[i as int] != v[i + 1]);
    }
    None
}

// R5 · a multi-trigger `#[trigger] s[i] < #[trigger] s[j]` changes what the CONTEXT can use: the
// quantifier gives the instance (i, j) only when the terms s[i] AND s[j] both occur in what is known
// or asked. Here s[1] occurs nowhere, so the instances through the middle element are not used
// until a line mentions s[1].
proof fn r5_middle(s: Seq<u64>)
    requires
        rising(s),
        s.len() == 3,
    ensures
        s[0] + 2 <= s[2],
{
    // ? assert(s[0] + 2 <= s[2]);
    assert(s[0] < s[1]);  // ◀ R5
}

// R6 · `assert forall|i: int, j: int| P(i, j) implies Q(i, j) by { … }` changes the CONTEXT: inside
// the block i, j are arbitrary with P(i, j) known, and the block proves Q(i, j); afterwards
// `forall|i, j| P(i, j) ==> Q(i, j)` is known. The block is the place for the step one pair needs,
// here the middle term s[m] (R5).
proof fn r6_split(s: Seq<u64>, m: int)
    requires
        rising(s),
        0 <= m < s.len(),
    ensures
        forall|i: int, j: int| 0 <= i < m < j < s.len() ==> #[trigger] s[i] + 2 <= #[trigger] s[j],
{
    assert forall|i: int, j: int| 0 <= i < m < j < s.len() implies #[trigger] s[i] + 2 <= #[trigger] s[j] by {
        // ? assert(i < m);
        assert(s[i] < s[m]);  // ◀ R6
    }
}

// R7 · `proof { l(x); }` in exec code changes the CONTEXT: the proof fn l's requires at x become a
// goal there, and its ensures at x become known for the lines after it.
fn r7_gap(v: &Vec<u64>) -> (d: u64)
    requires
        rising(v@),
        v.len() == 3,
    ensures
        d >= 2,
{
    proof {
        r5_middle(v@);  // ◀ R7
    }
    v[2] - v[0]
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R4: two pointers moving inward find a pair i < j, i + j == v.len() - 1, with
// v[i] != v[j] (a palindrome check). The invariant is a WINDOW: every index outside [lo, hi] has
// been checked against its mirror. When the loop stops the window holds at most the middle index,
// which mirrors itself, so the window invariant is the None arm.
fn w1_mirror_mismatch(v: &Vec<u64>) -> (r: Option<(usize, usize)>)
    ensures
        match r {
            Some((i, j)) => i < j < v.len() && i + j + 1 == v.len() && v[i as int] != v[j as int],
            None => forall|k: int| 0 <= k < v.len() ==> #[trigger] v[k] == v[v.len() - 1 - k],
        },
{
    if v.len() == 0 {
        return None;  // ◀ W1
    }
    let mut lo: usize = 0;
    let mut hi: usize = v.len() - 1;
    while lo < hi
        invariant
            lo + hi + 1 == v.len(),  // ◀ W1
            forall|k: int| 0 <= k < v.len() && (k < lo || k > hi) ==> #[trigger] v[k] == v[v.len() - 1 - k],  // ◀ W1
        decreases hi - lo + 1,
    {
        if v[lo] != v[hi] {
            return Some((lo, hi));  // ◀ W1
        }
        lo = lo + 1;
        hi = hi - 1;
    }
    None
}

} // verus!
