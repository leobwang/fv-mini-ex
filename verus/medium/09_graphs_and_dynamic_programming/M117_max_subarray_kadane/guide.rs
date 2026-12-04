/* Guide for M117 (Maximum subarray sum (Kadane)).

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
  - From a terminal: `tools/check-file verus/medium/09_graphs_and_dynamic_programming/M117_max_subarray_kadane/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M117` runs every experiment and prints what it says.
  - To try a checkpoint of the SKELETON, edit problem.rs in place and restore it (tools/check-file
    accepts only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sum, no i32 slices).
Assumed: Verus basics (fn, requires/ensures, for and while loops with invariants, i8/i32/i64,
Vec and v@, spec fn, proof fn), and M037: recursive spec fns on Seq that peel off the last
element, the drop_last =~= unfold, loop isolation, overflow bounds of the form t <= i * K.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// net(d) = d[0] + d[1] + ... + d[len - 1], the net change over a list of signed daily changes d.
// Like most recursive spec fns on sequences it peels off the LAST element. A slice d[x..k) is
// d.subrange(x, k), so its net change is net(d.subrange(x, k)); the empty slice (x == k) has 0.
pub open spec fn net(d: Seq<i8>) -> int
    decreases d.len(),
{
    if d.len() == 0 { 0 } else { net(d.drop_last()) + d.last() }
}

// ==== Part R ==================================================================================

// R1 · `let ghost mut w: int = 0;` with `proof { w = e; }` changes the CONTEXT: w is a spec-only
// variable that remembers WHERE the current answer came from. The invariant `v[w] == m` ties the
// answer m to the witness index w, and an `exists` goal is proved from that term (the verifier
// finds no witness by itself).
fn r1_witness(v: &Vec<i8>) -> (m: i8)
    requires
        v.len() >= 1,
    ensures
        exists|k: int| 0 <= k < v.len() && v[k] == m,
        forall|k: int| 0 <= k < v.len() ==> v[k] <= m,
{
    let mut m: i8 = v[0];
    let ghost mut w: int = 0;
    for i in 1..v.len()
        invariant
            0 <= w < v.len(),
            v[w] == m,
            forall|k: int| 0 <= k < i ==> v[k] <= m,
    {
        if v[i] > m {
            m = v[i];
            proof { w = i as int; }  // ◀ R1
        }
    }
    // ? assert(exists|k: int| 0 <= k < v.len() && v[k] == m);
    m
}

// R2 · a running value that is RESET to 0 when it drops below 0 stays in 0 ..= i * 127, and both
// ends of that bound go in the invariant: the upper end stops `t + v[i]` overflowing, the lower
// end stops it underflowing (an i8 can be -128). Both are linear (a variable times a literal), so
// the verifier keeps them without help.
fn r2_clip(v: &Vec<i8>) -> (t: i32)
    requires
        v.len() <= 1000,
    ensures
        0 <= t <= v.len() * 127,
{
    let mut t: i32 = 0;
    for i in 0..v.len()
        invariant
            v.len() <= 1000,
            0 <= t,  // ◀ R2
            t <= i * 127,  // ◀ R2
    {
        let s = t + v[i] as i32;
        if s > 0 {
            t = s;
        } else {
            t = 0;
        }
    }
    t
}

// R3 · `assert forall|x: int| R(x) implies Q(x) by { … }` changes the CONTEXT: the block proves
// Q(x) for an arbitrary x with R(x) known, and afterwards Q(x) is known for EVERY such x. Here Q
// unfolds net one element on every slice that ends at k + 1, whatever its start x: the =~= step
// of M037 (drop_last of the longer slice is the shorter one), once per start.
proof fn r3_every_start(d: Seq<i8>, k: int)
    requires
        0 <= k < d.len(),
    ensures
        forall|x: int| 0 <= x <= k ==> #[trigger] net(d.subrange(x, k + 1)) == net(d.subrange(x, k)) + d[k],
{
    // ? assert(net(d.subrange(0, k + 1)) == net(d.subrange(0, k)) + d[k]);
    assert forall|x: int| 0 <= x <= k implies #[trigger] net(d.subrange(x, k + 1)) == net(d.subrange(x, k)) + d[k] by {
        assert(d.subrange(x, k + 1).drop_last() =~= d.subrange(x, k));  // ◀ R3
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + M037's unfold: the best prefix of d, d[0..w), with its net change m and its
// end w as a ghost witness. The running total t can go below 0 here, so its bound has two sides.
//   invariant: t is the net of d[0..i); m is the net of d[0..w) (R1); no prefix seen so far beats m.
fn w1_best_prefix(d: &Vec<i8>) -> (m: i32)
    requires
        d.len() <= 1000,
    ensures
        exists|k: int| 0 <= k <= d.len() && net(#[trigger] d@.subrange(0, k)) == m,
        forall|k: int| 0 <= k <= d.len() ==> net(#[trigger] d@.subrange(0, k)) <= m,
{
    let mut t: i32 = 0;
    let mut m: i32 = 0;
    let ghost mut w: int = 0;
    for i in 0..d.len()
        invariant
            d.len() <= 1000,
            -128 * i <= t <= 127 * i,
            t == net(d@.subrange(0, i as int)),
            0 <= w <= i && m == net(d@.subrange(0, w)),  // ◀ W1
            forall|k: int| 0 <= k <= i ==> net(#[trigger] d@.subrange(0, k)) <= m,  // ◀ W1
    {
        assert(d@.subrange(0, i + 1).drop_last() =~= d@.subrange(0, i as int));
        t = t + d[i] as i32;
        if t > m {
            m = t;
            proof { w = i + 1; }  // ◀ W1
        }
    }
    m
}

// W2 · R2 + R3 in a loop: with no negative entries, the net of every slice ENDING at i is at most
// the running total t. The invariant quantifies over the start x, so each pass unfolds net at
// every start at once (R3). Its trigger mentions the index i, so the loop is a `while` loop with
// its own `i` (see Traps in cheatsheet.md).
fn w2_slices_ending_here(v: &Vec<i8>) -> (t: i32)
    requires
        v.len() <= 1000,
        forall|j: int| 0 <= j < v.len() ==> #[trigger] v[j] >= 0,
    ensures
        forall|x: int| 0 <= x <= v.len() ==> net(#[trigger] v@.subrange(x, v.len() as int)) <= t,
{
    let mut t: i32 = 0;
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v.len() <= 1000,
            forall|j: int| 0 <= j < v.len() ==> #[trigger] v[j] >= 0,
            0 <= t <= i * 127,
            forall|x: int| 0 <= x <= i ==> net(#[trigger] v@.subrange(x, i as int)) <= t,  // ◀ W2
        decreases v.len() - i,
    {
        assert forall|x: int| 0 <= x <= i implies #[trigger] net(v@.subrange(x, i + 1)) == net(v@.subrange(x, i as int)) + v[i as int] by {
            assert(v@.subrange(x, i + 1).drop_last() =~= v@.subrange(x, i as int));  // ◀ W2
        }
        t = t + v[i] as i32;
        i = i + 1;
    }
    t
}

} // verus!
