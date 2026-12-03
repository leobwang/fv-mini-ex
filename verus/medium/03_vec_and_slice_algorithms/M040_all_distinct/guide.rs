/* Guide for M040 (All distinct).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M040_all_distinct/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M040` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (two Vecs, not one).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u8/u64/usize, Vec and v@,
loop isolation: a loop sees only its invariant), M030's early `return` from a loop, and M032's
`return false` against an `ensures b <==> forall ...` (R4 recaps it).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: every entry works on plain Vecs of u8. In the comments, rel(x, y) stands for the relation
// a pair must satisfy; R2 and R3 use rel(x, y) = x <= y.

// ==== Part R ==================================================================================

// R1 · a nested `for j in (i + 1)..n` changes the CONTEXT inside the inner loop: like any loop it
// is isolated, so it does not see the outer loop's invariant (here n == v.len()); restate what its
// body needs. It does see its own range, i + 1 <= j < n, which gives i < j and so i < n for free.
fn r1_some_rise(v: &Vec<u8>) -> (b: bool) {
    let n = v.len();
    for i in 0..n
        invariant
            n == v.len(),
    {
        for j in (i + 1)..n
            invariant
                n == v.len(),  // ◀ R1
        {
            // ? assert(i < j && j < n);
            if v[i] < v[j] {
                return true;
            }
        }
    }
    false
}

// R2 · a scan of ROW i, everything to the right of a fixed index i, keeps the invariant "the part of
// the row scanned so far is right", `forall|q: int| i < q < j ==> rel(v[i], v[q])`. It holds at
// j = i + 1 (an empty range); at the end of the loop (j = v.len()) it covers the whole row.
fn r2_row(v: &Vec<u8>, i: usize) -> (b: bool)
    requires
        i < v.len(),
    ensures
        b ==> forall|q: int| i < q < v.len() ==> v[i as int] <= v[q],
{
    for j in (i + 1)..v.len()
        invariant
            forall|q: int| i < q < j ==> v[i as int] <= v[q],  // ◀ R2
    {
        if v[i] > v[j] {
            return false;
        }
    }
    // ? assert(forall|q: int| i < q < v.len() ==> v[i as int] <= v[q]);
    true
}

// R3 · a two-index invariant changes the GOAL LIST of the outer loop: "every pair whose SMALLER
// index is below i is right",
// `forall|p: int, q: int| 0 <= p < i && p < q < v.len() ==> rel(v[p], v[q])` (rows 0 .. i-1 done).
// Inside the inner loop it is not known (isolation). After the inner loop it is known again (the
// inner loop modifies neither v nor i, so facts about them survive it), and row i is known from
// R2's invariant at j = v.len(): together they are the invariant for i + 1. At i = v.len() it
// covers every pair p < q.
fn r3_rows_done(v: &Vec<u8>) -> (b: bool)
    ensures
        b ==> forall|p: int, q: int| 0 <= p < q < v.len() ==> v[p] <= v[q],
{
    for i in 0..v.len()
        invariant
            forall|p: int, q: int| 0 <= p < i && p < q < v.len() ==> v[p] <= v[q],  // ◀ R3
    {
        for j in (i + 1)..v.len()
            invariant
                forall|q: int| i < q < j ==> v[i as int] <= v[q],
        {
            // ? assert(forall|p: int, q: int| 0 <= p < i && p < q < v.len() ==> v[p] <= v[q]);
            if v[i] > v[j] {
                return false;
            }
        }
        // ? assert(forall|p: int, q: int| 0 <= p <= i && p < q < v.len() ==> v[p] <= v[q]);
    }
    true
}

// R4 (recap of M032) · `return false;` against an `ensures b <==> (forall …)` changes the GOAL
// LIST: on that path the postcondition becomes "the forall is false", proved right there. The
// verifier needs a counterexample, and finds it by itself when the bad entry was just read: the
// test `v[i] == 0` puts the term v[i] in the context, and the forall is tried at k = i.
fn r4_no_zero(v: &Vec<u8>) -> (b: bool)
    ensures
        b <==> (forall|k: int| 0 <= k < v.len() ==> v[k] != 0),
{
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < i ==> v[k] != 0,
    {
        if v[i] == 0 {
            // ? assert(!(forall|k: int| 0 <= k < v.len() ==> v[k] != 0));
            return false;  // ◀ R4
        }
    }
    true
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: do the Vecs a and b share no value? Every pair (p, q) with p in a and q in
// b is checked: a full rectangle, so the inner loop runs over all of b (0..b.len()), not a triangle.
//   outer invariant: every row below i is done (R3);
//   inner invariant: i < a.len() restated (R1: the inner loop does not see the outer range, and
//   0..b.len() says nothing about i), and row i so far (R2); on a match, return false (R4).
fn w1_disjoint(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool)
    ensures
        r <==> (forall|p: int, q: int| 0 <= p < a.len() && 0 <= q < b.len() ==> a[p] != b[q]),
{
    for i in 0..a.len()
        invariant
            forall|p: int, q: int| 0 <= p < i && 0 <= q < b.len() ==> a[p] != b[q],  // ◀ W1
    {
        for j in 0..b.len()
            invariant
                i < a.len(),  // ◀ W1
                forall|q: int| 0 <= q < j ==> a[i as int] != b[q],  // ◀ W1
        {
            if a[i] == b[j] {
                return false;  // ◀ W1
            }
        }
    }
    true
}

} // verus!
