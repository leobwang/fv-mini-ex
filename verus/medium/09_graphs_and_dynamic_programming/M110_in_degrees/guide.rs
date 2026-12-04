/* Guide for M110 (In-degree of every vertex).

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
  - From a terminal: `tools/check-file verus/medium/09_graphs_and_dynamic_programming/M110_in_degrees/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M110` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no graph, no in-degrees).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64/usize, Vec and v@,
Vec::new, push and vec![x; n], spec fn, proof fn, recursive spec fns on Seq).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// fits(t, m) = every entry of every row of the table t is below m. Its trigger is t[x][k] on the
// Seq it is given: for fits(t.deep_view(), m) that is t.deep_view()[x][k].
pub open spec fn fits(t: Seq<Seq<usize>>, m: int) -> bool {
    forall|x: int, k: int| 0 <= x < t.len() && 0 <= k < t[x].len() ==> #[trigger] t[x][k] < m
}

// hits(s, c) = how many entries of s equal c. It peels off the LAST entry, like most recursive
// spec fns on sequences: hits(s, c) is defined from hits(s.drop_last(), c).
pub open spec fn hits(s: Seq<usize>, c: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { hits(s.drop_last(), c) + if s.last() == c { 1nat } else { 0nat } }
}

// cells(t, r) = how many entries the rows 0 .. r-1 of the table t hold together. It recurses on
// the row index r, not on a sequence.
pub open spec fn cells(t: Seq<Seq<u32>>, r: int) -> nat
    decreases r,
{
    if r <= 0 { 0 } else { cells(t, r - 1) + t[r - 1].len() }
}

// ==== Part R ==================================================================================

// R1 · `vec![0u64; m]` and `h.set(v, h[v] + 1)` change the CONTEXT. After `vec!`, h has m entries,
// all 0. `h.set(v, e)` needs v < h.len(); afterwards h[v] == e, the length is the same and every
// other entry is unchanged, and the verifier knows that by itself. `h[v] + 1` is exec arithmetic,
// so it also adds an overflow goal.
fn r1_bump(m: usize, v: usize) -> (h: Vec<u64>)
    requires
        v < m,
    ensures
        h.len() == m,
        h[v as int] == 1,
        forall|x: int| 0 <= x < m && x != v ==> h[x] == 0,
{
    let mut h: Vec<u64> = vec![0u64; m];
    // ? assert(h[v as int] == 0);
    h.set(v, h[v] + 1);  // ◀ R1
    h
}

// R2 · a loop inside a loop is isolated from the outer one too. The inner loop sees neither the
// function's `requires`, nor the outer loop's invariant, nor the outer index's range r < t.len().
// It changes the CONTEXT inside the inner loop: whatever it needs is restated in ITS invariant.
fn r2_nested(t: &Vec<Vec<u32>>) -> (z: bool)
    requires
        t.len() <= 1000,
{
    let mut z = false;
    for r in 0..t.len()
        invariant
            t.len() <= 1000,
    {
        for k in 0..t[r].len()
            invariant
                r < t.len(),  // ◀ R2
        {
            // ? assert(t.len() <= 1000);
            if t[r][k] == 0 {
                z = true;
            }
        }
    }
    z
}

// R3 · `assert(t.deep_view()[r as int][k as int] == v);` after the exec read `let v = t[r][k];`
// changes the CONTEXT. The read gives a fact about t@[r]@[k]. fits(t.deep_view(), m) is a forall
// whose trigger, on that argument, is t.deep_view()[x][k]: a term about t@[r]@[k] does not
// instantiate it, and neither does the spec Vec index t[r as int][k as int] (second probe). The
// assert mentions the deep_view term, the forall fires, and v < m becomes known.
fn r3_bridge(t: &Vec<Vec<usize>>, h: &Vec<u64>, r: usize, k: usize) -> (y: u64)
    requires
        fits(t.deep_view(), h.len() as int),
        r < t.len(),
        k < t[r as int].len(),
{
    let v = t[r][k];
    // ? assert(v < h.len());
    // ? assert(t[r as int][k as int] < h.len());
    assert(t.deep_view()[r as int][k as int] == v);  // ◀ R3
    h[v]
}

// R4 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT. To
// unfold hits(s.subrange(0, k + 1), c) one entry, the verifier needs "the longer prefix without its
// last entry is the shorter prefix". It does not see that by itself: `=~=` makes it compare the two
// sequences element by element (extensionality), and afterwards the unfolding works.
proof fn r4_unfold(s: Seq<usize>, k: int, c: int)
    requires
        0 <= k < s.len(),
    ensures
        hits(s.subrange(0, k + 1), c) == hits(s.subrange(0, k), c) + if s[k] == c { 1nat } else { 0nat },
{
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R4
}

// R5 · `assert(s.subrange(0, s.len() as int) =~= s);` changes the CONTEXT: the prefix of full
// length is the whole sequence. After a loop over all of s, an invariant about the prefix then
// becomes a fact about s.
proof fn r5_whole(s: Seq<usize>, c: int)
    ensures
        hits(s.subrange(0, s.len() as int), c) == hits(s, c),
{
    assert(s.subrange(0, s.len() as int) =~= s);  // ◀ R5
}

// R6 · a counter bumped in a nested loop needs a two-level bound: `c <= r * 1000` in the outer
// loop and `c <= r * 1000 + k` in the inner one, where 1000 bounds every row's length. It changes
// the GOAL LIST: one more invariant per loop, and in exchange `c + 1` cannot overflow. Both are
// linear (a variable times a literal), so the verifier proves them without help.
fn r6_bound(t: &Vec<Vec<u32>>) -> (c: u32)
    requires
        t.len() <= 1000,
        forall|x: int| 0 <= x < t.len() ==> #[trigger] t[x].len() <= 1000,
    ensures
        c <= t.len() * 1000,
{
    let mut c: u32 = 0;
    for r in 0..t.len()
        invariant
            t.len() <= 1000,
            forall|x: int| 0 <= x < t.len() ==> #[trigger] t[x].len() <= 1000,
            c <= r * 1000,
    {
        for k in 0..t[r].len()
            invariant
                r < t.len() <= 1000,
                t[r as int].len() <= 1000,
                c <= r * 1000 + k,  // ◀ R6
        {
            c = c + 1;
        }
    }
    c
}

// ==== Part W ==================================================================================

// W1 · R1 + R4 + R5: a histogram. h[x] counts how often x occurs in s, for every x < m.
//   invariant: every bucket is right for the scanned prefix (one forall over all buckets);
//   body: unfold hits one entry (R4), then bump bucket v (R1): only that bucket changes;
//   after the loop: the scanned prefix is all of s (R5).
fn w1_histogram(s: &Vec<usize>, m: usize) -> (h: Vec<u64>)
    requires
        forall|j: int| 0 <= j < s.len() ==> #[trigger] s[j] < m,
    ensures
        h.len() == m,
        forall|x: int| 0 <= x < m ==> #[trigger] h[x] == hits(s@, x),
{
    let mut h: Vec<u64> = vec![0u64; m];
    for i in 0..s.len()
        invariant
            forall|j: int| 0 <= j < s.len() ==> #[trigger] s[j] < m,
            h.len() == m,
            forall|x: int| 0 <= x < m ==> #[trigger] h[x] == hits(s@.subrange(0, i as int), x),  // ◀ W1
            forall|x: int| 0 <= x < m ==> #[trigger] h[x] <= i,  // ◀ W1
    {
        let v = s[i];
        assert(s@.subrange(0, i + 1).drop_last() =~= s@.subrange(0, i as int));  // ◀ W1
        h.set(v, h[v] + 1);
    }
    assert(s@.subrange(0, s.len() as int) =~= s@);  // ◀ W1
    h
}

// W2 · R2 + R6: count the entries of a table, exactly. The outer invariant is cells of the rows
//   done; the inner one adds the k entries of row r seen so far. After the inner loop, cells at
//   r + 1 unfolds by itself (it recurses on an int, and r + 1 - 1 is r): no step is needed there.
fn w2_cells(t: &Vec<Vec<u32>>) -> (c: u32)
    requires
        t.len() <= 1000,
        forall|x: int| 0 <= x < t.len() ==> #[trigger] t[x].len() <= 1000,
    ensures
        c == cells(t.deep_view(), t.len() as int),
{
    let mut c: u32 = 0;
    for r in 0..t.len()
        invariant
            t.len() <= 1000,
            forall|x: int| 0 <= x < t.len() ==> #[trigger] t[x].len() <= 1000,
            c == cells(t.deep_view(), r as int),  // ◀ W2
            c <= r * 1000,
    {
        for k in 0..t[r].len()
            invariant
                r < t.len() <= 1000,
                t[r as int].len() <= 1000,
                c == cells(t.deep_view(), r as int) + k,  // ◀ W2
                c <= r * 1000 + k,
        {
            c = c + 1;
        }
        // ? assert(cells(t.deep_view(), r + 1) == cells(t.deep_view(), r as int) + t[r as int].len());
    }
    c
}

} // verus!
