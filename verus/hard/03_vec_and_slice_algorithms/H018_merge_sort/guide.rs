/* Guide for H018 (Merge sort).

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
  - From a terminal: `tools/check-file verus/hard/03_vec_and_slice_algorithms/H018_merge_sort/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H018` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sorting, no merge, no split
of one range into two).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, u32/u64, Vec and
v@, Seq and subrange, spec fn, proof fn, assert(s =~= t)).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// ascending(q): every element is <= every LATER one (i < j; the exercise's own spec says i <= j,
// which means the same).
pub open spec fn ascending(q: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < q.len() ==> q[i] <= q[j]
}

// ==== Part R ==================================================================================

// R1 · `vstd::seq_lib::lemma_multiset_commutative(a, b);` changes the CONTEXT: afterwards
// (a + b).to_multiset() == a.to_multiset().add(b.to_multiset()) is known, so the multiset of a
// concatenation is the union (`add`) of the two multisets. The verifier never derives it alone:
// it is a proof by induction inside vstd.
proof fn r1_concat(a: Seq<u8>, b: Seq<u8>, x: u8)
    ensures
        (a + b).to_multiset().count(x) == a.to_multiset().count(x) + b.to_multiset().count(x),
{
    // ? assert((a + b).to_multiset() =~= a.to_multiset().add(b.to_multiset()));
    vstd::seq_lib::lemma_multiset_commutative(a, b);  // ◀ R1
}

// R2 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;` changes the CONTEXT for the rest
// of the function: s.push(x).to_multiset() == s.to_multiset().insert(x) (one more x), and
// s.to_multiset().len() == s.len() (so an empty sequence has the empty multiset), for every s, x.
// A loop body does NOT see a `broadcast use` written before the loop: write it again inside the
// body (W2 shows both).
proof fn r2_push(s: Seq<u8>, x: u8)
    ensures
        s.push(x).to_multiset().count(x) == s.to_multiset().count(x) + 1,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R2
    // ? assert(Seq::<u8>::empty().to_multiset().len() == 0);
}

// R3 · `assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));` changes the CONTEXT. R2
// speaks about `push`, but a loop's invariant speaks about prefixes `subrange(0, k)`. Equal
// sequences have equal multisets, so first show the longer prefix IS the shorter one with s[k]
// pushed (element by element, `=~=`); then R2's push fact applies to it.
proof fn r3_prefix(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        s.subrange(0, k + 1).to_multiset() == s.subrange(0, k).to_multiset().insert(s[k]),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    // ? assert(s.subrange(0, k + 1).to_multiset().len() == k + 1);
    assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));  // ◀ R3
}

// R4 · a `while` loop in exec code needs `decreases e`: it changes the GOAL LIST (e >= 0, and e
// shrinks on every pass). With two cursors i, j that each pass advances one of, the guard is
// `i < n || j < m` and the measure is the work left, n + m - i - j. After the loop the negated
// guard and the invariant give i == n and j == m.
fn r4_two_cursors(n: u32, m: u32) -> (c: u64)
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
        decreases n + m - i - j,  // ◀ R4
    {
        if i < n {
            i = i + 1;
        } else {
            j = j + 1;
        }
        c = c + 1;
    }
    // ? assert(i == n && j == m);
    c
}

// R5 · a Vec built in ascending order keeps the invariant `w.len() > 0 ==> w@.last() <= x`, where
// x bounds what comes next. It changes the GOAL LIST: one more invariant to keep, and in exchange
// pushing any value >= x keeps `ascending(w@)`, since everything already in w is <= its last
// element. `w@.last()` is w's last element; it means something only when w.len() > 0, hence the
// guard.
fn r5_running_max(v: &Vec<u64>) -> (w: Vec<u64>)
    ensures
        w.len() == v.len(),
        ascending(w@),
{
    let mut w: Vec<u64> = Vec::new();
    let mut m: u64 = 0;
    for i in 0..v.len()
        invariant
            w.len() == i,
            ascending(w@),
            w.len() > 0 ==> w@.last() <= m,  // ◀ R5
    {
        if v[i] > m {
            m = v[i];
        }
        w.push(m);
        // ? assert(w@.last() == m);
    }
    w
}

// R6 · an exec fn that calls itself needs `decreases e` in its signature: it changes the GOAL
// LIST (each recursive call must make e smaller, e >= 0). Recursing on the two halves of
// [lo, hi) with mid = lo + (hi - lo) / 2, the measure hi - lo shrinks on both calls as long as
// hi - lo >= 2. (lo + hi) / 2 would compute lo + hi in usize, which can overflow.
fn r6_range_max(v: &Vec<u64>, lo: usize, hi: usize) -> (r: u64)
    requires
        lo < hi <= v.len(),
    ensures
        forall|k: int| lo <= k < hi ==> v[k] <= r,
    decreases hi - lo,  // ◀ R6
{
    if hi - lo == 1 {
        v[lo]
    } else {
        // ? let bad: usize = (lo + hi) / 2;
        let mid = lo + (hi - lo) / 2;
        let a = r6_range_max(v, lo, mid);
        let b = r6_range_max(v, mid, hi);
        if a >= b { a } else { b }
    }
}

// ==== Part W ==================================================================================

// W1 · R1 twice + `=~=`: rotating a sequence (moving its first k elements to the back) keeps its
// multiset. Show s IS the front + the back (`=~=`), then R1 on both concatenations.
proof fn w1_rotate(s: Seq<u8>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        (s.subrange(k, s.len() as int) + s.subrange(0, k)).to_multiset() == s.to_multiset(),
{
    assert(s =~= s.subrange(0, k) + s.subrange(k, s.len() as int));  // ◀ W1
    vstd::seq_lib::lemma_multiset_commutative(s.subrange(0, k), s.subrange(k, s.len() as int));  // ◀ W1
    vstd::seq_lib::lemma_multiset_commutative(s.subrange(k, s.len() as int), s.subrange(0, k));  // ◀ W1
}

// W2 · R2 + R3 + R4: append b after a into a new Vec with one loop and two cursors, and prove the
// result's multiset is a's plus b's. Invariant: w's multiset is the union of the two prefixes
// consumed so far. The multiset facts (R2) are needed twice: once before the loop (for the
// invariant at the start) and once in the body, which does not see the first one. In the body,
// R3's =~= on the prefix that grows; after the loop, each prefix is the whole Vec.
fn w2_append(a: &Vec<u64>, b: &Vec<u64>) -> (w: Vec<u64>)
    ensures
        w@.to_multiset() == a@.to_multiset().add(b@.to_multiset()),
{
    let mut w: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    let mut j: usize = 0;
    proof { broadcast use vstd::seq_lib::group_to_multiset_ensures; }  // ◀ W2
    while i < a.len() || j < b.len()
        invariant
            i <= a.len(),
            j <= b.len(),
            w@.to_multiset() == a@.subrange(0, i as int).to_multiset().add(b@.subrange(0, j as int).to_multiset()),  // ◀ W2
        decreases a.len() + b.len() - i - j,
    {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ W2
        if i < a.len() {
            assert(a@.subrange(0, i + 1) =~= a@.subrange(0, i as int).push(a[i as int]));  // ◀ W2
            w.push(a[i]);
            i = i + 1;
        } else {
            assert(b@.subrange(0, j + 1) =~= b@.subrange(0, j as int).push(b[j as int]));  // ◀ W2
            w.push(b[j]);
            j = j + 1;
        }
    }
    assert(a@.subrange(0, a.len() as int) =~= a@);  // ◀ W2
    assert(b@.subrange(0, b.len() as int) =~= b@);  // ◀ W2
    w
}

} // verus!
