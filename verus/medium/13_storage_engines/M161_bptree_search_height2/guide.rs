/* Guide for M161 (Search a two-level B+-tree of fan-out 3).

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
  - From a terminal: `tools/check-file verus/medium/13_storage_engines/M161_bptree_search_height2/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M161` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (grade cut-offs and a shelf of
item rows, no tree).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants and decreases,
u32/usize, tuples, Vec and v@, spec fn, forall/exists, assert forall, Option).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// rising(v): the values of v strictly increase (grade cut-offs, for example).
spec fn rising(v: Seq<u32>) -> bool {
    forall|a: int, b: int| 0 <= a < b < v.len() ==> #[trigger] v[a] < #[trigger] v[b]
}

// A shelf: row i is a Vec of (item id, count) pairs.
struct Shelf {
    rows: Vec<Vec<(u32, u32)>>,
}

// tidy(s): row i holds only the ids of its band of ten, 10 * i <= id < 10 * i + 10.
spec fn tidy(s: &Shelf) -> bool {
    forall|i: int, j: int|
        0 <= i < s.rows.len() && 0 <= j < s.rows[i].len() ==>
        10 * i <= #[trigger] s.rows[i][j].0 < 10 * i + 10
}

// stocked(s, x, n): some row holds the pair (x, n).
spec fn stocked(s: &Shelf, x: u32, n: u32) -> bool {
    exists|i: int, j: int|
        0 <= i < s.rows.len() && 0 <= j < s.rows[i].len() && #[trigger] s.rows[i][j] == (x, n)
}

// ==== Part R ==================================================================================

// R1 · `while c < v.len() && v[c] <= x` with `invariant c <= v.len()` changes the CONTEXT after
// the loop: the verifier knows the invariant and that the condition is false, so c == v.len() or
// x < v[c]. `&&` evaluates v[c] only when c < v.len(), so the read is in bounds. The test is
// `<=`: a value equal to x is passed, so x lands to its right.
fn r1_grade(v: &Vec<u32>, x: u32) -> (c: usize)
    ensures
        c <= v.len(),
        c == v.len() || x < v[c as int],
{
    let mut c: usize = 0;
    while c < v.len() && v[c] <= x
        invariant
            c <= v.len(),  // ◀ R1
        decreases v.len() - c,
    {
        c = c + 1;
    }
    // ? assert(c < v.len() ==> v[c as int] != x);
    c
}

// R2 · `invariant forall|a: int| 0 <= a < c ==> v[a] <= x` changes the GOAL LIST: "every value
// passed so far is <= x". The body passes v[c] only when v[c] <= x, so the invariant is kept.
// Without it, the loop forgets what the passed values were.
fn r2_passed(v: &Vec<u32>, x: u32) -> (c: usize)
    ensures
        forall|a: int| 0 <= a < c ==> v[a] <= x,
{
    let mut c: usize = 0;
    while c < v.len() && v[c] <= x
        invariant
            c <= v.len(),
            forall|a: int| 0 <= a < c ==> v[a] <= x,  // ◀ R2
        decreases v.len() - c,
    {
        c = c + 1;
    }
    c
}

// R3 · `let row = &s.rows[i];` changes the CONTEXT: row == s.rows[i as int] is known, so row[j]
// is s.rows[i][j] (in spec code, s.rows[i][j] means s.rows@[i]@[j]). Inside a loop body that fact
// is forgotten, like any fact about a local from before the loop: restate it as an invariant
// when the body needs it, here for the `return` inside the loop. (After the loop it is known
// again: only the body is cut off from what came before.)
fn r3_first_empty(s: &Shelf, i: usize) -> (r: Option<usize>)
    requires
        i < s.rows.len(),
    ensures
        r matches Some(j) ==> j < s.rows[i as int].len() && s.rows[i as int][j as int].1 == 0,
{
    let row = &s.rows[i];
    for j in 0..row.len()
        invariant
            row == s.rows[i as int],  // ◀ R3
    {
        if row[j].1 == 0 {
            return Some(j);
        }
    }
    None
}

// R4 · `invariant forall|jj: int| 0 <= jj < j ==> row[jj].0 != x` changes the GOAL LIST: "no
// entry scanned so far has id x". A pass that does not return has row[j].0 != x, so the invariant
// is kept. At j = row.len() it says x is nowhere in the row.
fn r4_in_row(row: &Vec<(u32, u32)>, x: u32) -> (found: bool)
    ensures
        !found ==> forall|j: int| 0 <= j < row.len() ==> row[j].0 != x,
{
    for j in 0..row.len()
        invariant
            forall|jj: int| 0 <= jj < j ==> row[jj].0 != x,  // ◀ R4
    {
        if row[j].0 == x {
            return true;
        }
        // ? assert(row[j as int].0 != x);
    }
    false
}

// R5 · `assert forall|i, j| A implies s.rows[i][j].0 != x by { }` changes the CONTEXT. tidy's
// forall is triggered on the id s.rows[i][j].0, but the goal "no pair (x, n) anywhere" mentions
// only whole pairs s.rows[i][j], never their ids, so tidy is never used. Restating the goal on
// the id, even with an empty body, writes the trigger term for an arbitrary i, j: tidy fires,
// linear arithmetic finishes, and afterwards the original goal follows.
proof fn r5_beyond(s: &Shelf, x: u32)
    requires
        tidy(s),
        x >= 10 * s.rows.len(),
    ensures
        forall|n: u32| !stocked(s, x, n),
{
    assert forall|i: int, j: int| 0 <= i < s.rows.len() && 0 <= j < s.rows[i].len() implies s.rows[i][j].0 != x by {}  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 on rising cut-offs: c counts the cut-offs at or below x. Everything before c is
//   <= x (R2), and everything from c on is above x: v[c] is (R1's exit fact) and rising gives the rest.
fn w1_band(v: &Vec<u32>, x: u32) -> (c: usize)
    requires
        rising(v@),
    ensures
        c <= v.len(),
        forall|a: int| 0 <= a < c ==> v[a] <= x,
        forall|a: int| c <= a < v.len() ==> x < v[a],
{
    let mut c: usize = 0;
    while c < v.len() && v[c] <= x
        invariant
            c <= v.len(),  // ◀ W1
            forall|a: int| 0 <= a < c ==> v[a] <= x,  // ◀ W1
        decreases v.len() - c,
    {
        c = c + 1;
    }
    c
}

// W2 · R3 + R4 + R5 on a tidy shelf: x can only be in row x / 10. Scan that row (R3 restates the
//   row index, its band and the row; R4 records what was scanned) and return the row read with
//   the count. The `Some` witness needs no step: the read row[j] is the term stocked's `exists`
//   is triggered on. If x is not there, one assert forall on the id (R5) rules out every row:
//   row x / 10 by the scan, the others by tidy.
fn w2_count_of(s: &Shelf, x: u32) -> (r: (usize, Option<u32>))
    requires
        tidy(s),
        x < 10 * s.rows.len(),
    ensures
        r.0 < s.rows.len(),
        10 * r.0 <= x < 10 * r.0 + 10,
        r.1 matches Some(n) ==> stocked(s, x, n),
        r.1 is None ==> forall|n: u32| !stocked(s, x, n),
{
    let i = (x / 10) as usize;
    let row = &s.rows[i];
    for j in 0..row.len()
        invariant
            i < s.rows.len(),  // ◀ W2
            10 * i <= x < 10 * i + 10,  // ◀ W2
            row == s.rows[i as int],  // ◀ W2
            forall|jj: int| 0 <= jj < j ==> row[jj].0 != x,  // ◀ W2
    {
        if row[j].0 == x {
            return (i, Some(row[j].1));
        }
    }
    assert forall|a: int, j: int| 0 <= a < s.rows.len() && 0 <= j < s.rows[a].len() implies s.rows[a][j].0 != x by {}  // ◀ W2
    (i, None)
}

} // verus!
