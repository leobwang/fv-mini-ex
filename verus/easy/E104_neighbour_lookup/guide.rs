/* Guide for E104 (Neighbour lookup in adjacency lists).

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
  - From a terminal: `tools/check-file verus/easy/E104_neighbour_lookup/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E104` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no graph, no marks).
Assumed: Verus basics (fn, requires/ensures, Vec and v@, v[i] in exec and spec code, spec fn,
assert, forall with #[trigger], Seq::contains).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A table t: Vec<Vec<u8>> of rows (rows may have different lengths). all_small(s) says every
// cell of the nested sequence s is below 100. Its forall fires on the term s[i][j].
pub open spec fn all_small(s: Seq<Seq<u8>>) -> bool {
    forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s[i].len() ==> #[trigger] s[i][j] < 100
}

// ==== Part R ==================================================================================

// R1 · `t[i][j]` on a Vec<Vec<u8>> adds two goals to the GOAL LIST: i < t.len() for the outer
// read, and j < t[i].len() for the inner one. Afterwards the value read is t[i as int][j as int]
// in spec code (that is t@[i]@[j]: the view of row i of the view of t).
fn r1_read(t: &Vec<Vec<u8>>, i: usize, j: usize) -> (x: u8)
    requires
        i < t.len(),
        j < t[i as int].len(),  // ◀ R1
    ensures
        x == t[i as int][j as int],
{
    t[i][j]
}

// R2 · `t.deep_view()` is the whole table as a Seq<Seq<u8>>: views all the way down. It changes
// the CONTEXT only where it is mentioned: t.deep_view().len() == t.len(), and its entry (i, j)
// equals t[i][j], both known as soon as a probe names them. They are equal VALUES written as
// different TERMS, which matters for triggers (R3).
fn r2_deep(t: &Vec<Vec<u8>>, i: usize, j: usize) -> (x: u8)
    requires
        i < t.len(),
        j < t[i as int].len(),
    ensures
        x == t.deep_view()[i as int][j as int],
{
    let x = t[i][j];
    // ? assert(t.deep_view().len() == t.len());
    // ? assert(t.deep_view()[i as int] == t[i as int]@);
    x
}

// R3 · a forall over t.deep_view() fires only on a term t.deep_view()[i][j]. Reading t[i][j]
// puts the term t[i as int][j as int] in the CONTEXT, which is equal but not that term, so
// all_small says nothing about x yet. A bridge assert naming the deep_view entry adds the
// trigger term; the forall fires and x < 100 becomes known.
fn r3_bridge(t: &Vec<Vec<u8>>, i: usize, j: usize) -> (x: u8)
    requires
        all_small(t.deep_view()),
        i < t.len(),
        j < t[i as int].len(),
    ensures
        x < 100,
{
    let x = t[i][j];
    // ? assert(x < 100);
    assert(t.deep_view()[i as int][j as int] == x);  // ◀ R3
    x
}

// R4 · a GOAL `s.contains(x)` is an exists: some index k with s[k] == x. The verifier does not
// search for k; it needs a term s[k] in the context. For the row t[i]@ the read t[i][j] supplies
// one, so the probe is known. For the row t.deep_view()[i] only a term t.deep_view()[i][j] does:
// the same bridge assert as R3.
fn r4_witness(t: &Vec<Vec<u8>>, i: usize, j: usize) -> (x: u8)
    requires
        i < t.len(),
        j < t[i as int].len(),
    ensures
        t.deep_view()[i as int].contains(x),
{
    let x = t[i][j];
    // ? assert(t[i as int]@.contains(x));
    assert(t.deep_view()[i as int][j as int] == x);  // ◀ R4
    x
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4: read a cell, use it to index a 100-entry price list, and show that the row
// contains the cell. One bridge assert serves both: it fires all_small (so x < price.len()) and
// it is the contains witness.
fn w1_price_of_cell(t: &Vec<Vec<u8>>, price: &Vec<u64>, i: usize, j: usize) -> (p: u64)
    requires
        all_small(t.deep_view()),
        price.len() == 100,
        i < t.len(),
        j < t[i as int].len(),
    ensures
        p == price[t[i as int][j as int] as int],
        t.deep_view()[i as int].contains(t[i as int][j as int]),
{
    let x = t[i][j];
    assert(t.deep_view()[i as int][j as int] == x);  // ◀ W1
    price[x as usize]
}

} // verus!
