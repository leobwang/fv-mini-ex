/* Guide for M045 (Merge two sorted Vecs).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M045_merge/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M045` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no merge, no two inputs).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, u32/u64, Vec and
v@, Seq and subrange, spec fn, proof fn, assert(s =~= t)).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// ascending(t): every element is <= every later one.
pub open spec fn ascending(t: Seq<u32>) -> bool {
    forall|p: int, q: int| 0 <= p < q < t.len() ==> t[p] <= t[q]
}

// ==== Part R ==================================================================================

// R1 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;` at file level (outside every fn)
// changes the CONTEXT of every function in the file, loop bodies included: for every s and x,
// s.push(x).to_multiset() == s.to_multiset().insert(x) (one more x), and
// s.to_multiset().len() == s.len() (so an empty sequence has the empty multiset). Here a module
// stands in for a file: its `broadcast use` covers every fn in the module. (Written inside a fn
// body instead, it is NOT seen inside that fn's loop bodies.)
mod r1_file_level {
    use vstd::prelude::*;

    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R1

    fn r1_repeat(x: u32, n: u32) -> (w: Vec<u32>)
        ensures
            w@.to_multiset().count(x) == n,
    {
        let mut w: Vec<u32> = Vec::new();
        // ? assert(w@.to_multiset().len() == 0);
        for i in 0..n
            invariant
                w@.to_multiset().count(x) == i,
        {
            w.push(x);
        }
        w
    }
}

// R2 · `assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));` changes the CONTEXT. R1
// speaks about `push`, but a loop's invariant speaks about prefixes `subrange(0, k)`, and
// `to_multiset` does not see through `subrange`. Equal sequences have equal multisets, so first
// show the longer prefix IS the shorter one with s[k] pushed; then R1's push fact applies.
proof fn r2_prefix(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        s.subrange(0, k + 1).to_multiset() == s.subrange(0, k).to_multiset().insert(s[k]),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    // ? assert(s.subrange(0, k + 1).to_multiset().len() == k + 1);
    assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));  // ◀ R2
}

// R3 · a `while` loop with two cursors needs `decreases e`: it changes the GOAL LIST (e >= 0, and e
// shrinks on every pass). Each pass advances one of i, j; the guard `i < n || j < m` runs until
// both are done, and the measure is the work left, n + m - i - j. After the loop the negated guard
// and the bounds in the invariant give i == n and j == m.
fn r3_two_cursors(n: u32, m: u32) -> (c: u64)
    ensures
        c == n + m,
{
    let mut i: u32 = 0;
    let mut j: u32 = 0;
    let mut c: u64 = 0;
    while i < n || j < m
        invariant
            i <= n,
            j <= m,
            c == i + j,
        decreases n + m - i - j,  // ◀ R3
    {
        if j >= m || (i < n && i <= j) {
            i = i + 1;
        } else {
            j = j + 1;
        }
        c = c + 1;
    }
    // ? assert(i == n && j == m);
    c
}

// R4 · loop isolation changes the CONTEXT inside a loop: the body and the invariant do NOT see
// the function's `requires`, only the invariant and the loop's own facts. A quantified
// precondition such as `ascending(v@)` that one pass of the body needs is restated in the
// invariant; it then also holds trivially at the start.
fn r4_running_max(v: &Vec<u32>) -> (m: u32)
    requires
        v.len() > 0,
        ascending(v@),
    ensures
        m == v[v.len() - 1],
{
    let mut m: u32 = v[0];
    for i in 1..v.len()
        invariant
            ascending(v@),  // ◀ R4
            m == v[i - 1],
    {
        // ? assert(v[i - 1] <= v[i as int]);
        if v[i] > m {
            m = v[i];
        }
    }
    m
}

// R5 · a Vec w built in ascending order from an ascending input keeps the invariant "everything
// in w is <= the next candidate": `forall|k: int| 0 <= k < w.len() ==> (i < v.len() ==> w[k] <= v[i])`.
// It changes the GOAL LIST: one more invariant to keep, and in exchange pushing the candidate keeps
// `ascending(w@)`. It is kept because the input is ascending (the next candidate is >= this one).
// The guard `i < v.len() ==>` is there because v[i] means nothing once the input is used up.
fn r5_keep_even(v: &Vec<u32>) -> (w: Vec<u32>)
    requires
        ascending(v@),
    ensures
        ascending(w@),
{
    let mut w: Vec<u32> = Vec::new();
    for i in 0..v.len()
        invariant
            ascending(v@),
            ascending(w@),
            forall|k: int| 0 <= k < w.len() ==> (i < v.len() ==> w[k] <= v[i as int]),  // ◀ R5
    {
        // ? assert(forall|k: int| 0 <= k < w.len() ==> w[k] <= v[i as int]);
        if v[i] % 2 == 0 {
            w.push(v[i]);
        }
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: split v into its even and its odd elements, and prove that together they hold
// exactly v's elements. Invariant: the two outputs' multisets add up to the multiset of the
// scanned prefix. In the body, R2's =~= on the prefix that grows; after the loop the scanned
// prefix is all of v (one more =~=).
mod w1_split {
    use vstd::prelude::*;

    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ W1

    fn w1_split(v: &Vec<u32>) -> (res: (Vec<u32>, Vec<u32>))
        ensures
            res.0@.to_multiset().add(res.1@.to_multiset()) == v@.to_multiset(),
    {
        let mut ev: Vec<u32> = Vec::new();
        let mut od: Vec<u32> = Vec::new();
        for i in 0..v.len()
            invariant
                ev@.to_multiset().add(od@.to_multiset()) == v@.subrange(0, i as int).to_multiset(),  // ◀ W1
        {
            assert(v@.subrange(0, i + 1) =~= v@.subrange(0, i as int).push(v[i as int]));  // ◀ W1
            if v[i] % 2 == 0 {
                ev.push(v[i]);
            } else {
                od.push(v[i]);
            }
        }
        // ? assert(ev@.to_multiset().add(od@.to_multiset()) == v@.to_multiset());
        assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W1
        (ev, od)
    }
}

// W2 · R4 + R5: clamp an ascending v at t (w[k] is the smaller of v[k] and t); w stays ascending.
// Invariant: v's order restated (R4), and everything in w is <= t and <= the next candidate (R5).
fn w2_clamp(v: &Vec<u32>, t: u32) -> (w: Vec<u32>)
    requires
        ascending(v@),
    ensures
        w.len() == v.len(),
        ascending(w@),
{
    let mut w: Vec<u32> = Vec::new();
    for i in 0..v.len()
        invariant
            ascending(v@),  // ◀ W2
            w.len() == i,
            ascending(w@),
            forall|k: int| 0 <= k < w.len() ==> w[k] <= t && (i < v.len() ==> w[k] <= v[i as int]),  // ◀ W2
    {
        if v[i] < t {
            w.push(v[i]);
        } else {
            w.push(t);
        }
    }
    w
}

} // verus!
