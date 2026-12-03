/* Guide for M041 (Longest plateau).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M041_longest_plateau/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M041` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (minima, blocks of positive values).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, loop isolation, Vec and v@,
spec fn, proof fn), as in M037.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// ascent(s, i): position i is followed by a strictly larger element.
pub open spec fn ascent(s: Seq<i64>, i: int) -> bool {
    0 <= i && i + 1 < s.len() && s[i] < s[i + 1]
}

// positive(s, lo, hi): every element of s in the index range lo .. hi - 1 is > 0 (a block of
// positive values; it may be empty when lo == hi).
pub open spec fn positive(s: Seq<i64>, lo: int, hi: int) -> bool {
    0 <= lo <= hi <= s.len() && forall|k: int| lo <= k < hi ==> s[k] > 0
}

// ==== Part R ==================================================================================

// R1 · a WITNESS for `exists` changes the CONTEXT. To prove `exists|i: int| P(i)` the verifier must
// find a term `P(w)` it already knows (or an assertion that mentions one): it does not search for
// the value of i by itself. `assert(P(w));` for a concrete w puts that term in the context, and
// the exists follows.
proof fn r1_witness(s: Seq<i64>)
    requires
        s.len() == 3,
        s[1] < s[2],
    ensures
        exists|i: int| ascent(s, i),
{
    // ? assert(exists|i: int| ascent(s, i));
    assert(ascent(s, 1));  // ◀ R1
}

// R2 · a GHOST VARIABLE changes the CONTEXT: `let ghost mut w: int = 0;` is a variable that exists
// only for the proof (an `int`, never compiled); exec code updates it inside `proof { w = …; }`.
// A loop keeps the witness of an `exists` in it: the invariant states P(w), and each time the
// exec code changes what P is about, the proof block moves w to match.
fn r2_ghost(v: &Vec<i64>) -> (m: i64)
    requires
        v.len() > 0,
    ensures
        exists|i: int| 0 <= i < v.len() && v[i] == m,
{
    let mut m = v[0];
    let ghost mut w: int = 0;
    for i in 1..v.len()
        invariant
            0 <= w < v.len(),
            v[w] == m,  // ◀ R2
    {
        if v[i] < m {
            m = v[i];
            proof { w = i as int; }  // ◀ R2
        }
    }
    // ? assert(v[w] == m);
    m
}

// R3 · an OPTIMALITY INVARIANT changes the GOAL LIST: to end with "no candidate beats best", the
// loop keeps "no candidate inside the scanned part beats best", where "inside" is a bound on
// where the candidate ends (here a position j < i). At the end the scanned part is everything.
fn r3_best(v: &Vec<i64>) -> (m: i64)
    requires
        v.len() > 0,
    ensures
        forall|i: int| 0 <= i < v.len() ==> v[i] <= m,
{
    let mut m = v[0];
    for i in 1..v.len()
        invariant
            forall|j: int| 0 <= j < i ==> v[j] <= m,  // ◀ R3
    {
        // ? assert(v[i as int] <= m);
        if v[i] > m {
            m = v[i];
        }
    }
    m
}

// R4 · the CURRENT-BLOCK invariant changes the GOAL LIST: a variable s marks where the current
// block starts, the invariant says the block s .. i - 1 has the property, and the body RESETS s
// when an element breaks it. A second invariant records why the block starts at s and not
// earlier: the BOUNDARY fact about the element just before s.
fn r4_block(v: &Vec<i64>) -> (s: usize)
    ensures
        s <= v.len(),
        positive(v@, s as int, v.len() as int),
        s > 0 ==> v[s - 1] <= 0,
{
    let mut s: usize = 0;
    for i in 0..v.len()
        invariant
            s <= i <= v.len(),
            forall|j: int| s <= j < i ==> v[j] > 0,  // ◀ R4
            s > 0 ==> v[s - 1] <= 0,  // ◀ R4
    {
        if v[i] <= 0 {
            s = i + 1;
        }
    }
    s
}

// R5 · a BOUNDARY FACT changes the CONTEXT: it rules out every candidate that crosses it. Here
// s[m - 1] <= 0, so no positive block can contain position m - 1: a block that ends at hi >= m
// must start at m or later. The verifier gets this alone once the boundary fact is known, because
// the fact mentions s[m - 1], the term that instantiates the block's forall at k = m - 1.
proof fn r5_boundary(s: Seq<i64>, m: int, hi: int)
    requires
        0 < m <= hi <= s.len(),
        s[m - 1] <= 0,  // ◀ R5
    ensures
        forall|lo: int| positive(s, lo, hi) ==> m <= lo,
{
    // ? assert(!positive(s, m - 1, hi));
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: the minimum of v, with both halves of an optimality spec: m occurs in v (exists,
// kept by a ghost index w) and no element is smaller (forall, kept for the scanned part).
fn w1_min(v: &Vec<i64>) -> (m: i64)
    requires
        v.len() > 0,
    ensures
        exists|i: int| 0 <= i < v.len() && v[i] == m,
        forall|i: int| 0 <= i < v.len() ==> m <= v[i],
{
    let mut m = v[0];
    let ghost mut w: int = 0;
    for i in 1..v.len()
        invariant
            0 <= w < v.len(),
            v[w] == m,  // ◀ W1
            forall|j: int| 0 <= j < i ==> m <= v[j],  // ◀ W1
    {
        if v[i] < m {
            m = v[i];
            proof { w = i as int; }  // ◀ W1
        }
    }
    m
}

// W2 · R4 + R5: the longest positive block that ends at the end of v. The loop keeps the current
// block and its boundary (R4); after the loop the boundary rules out every longer block (R5).
fn w2_last_block(v: &Vec<i64>) -> (s: usize)
    ensures
        s <= v.len(),
        positive(v@, s as int, v.len() as int),
        forall|lo: int| positive(v@, lo, v.len() as int) ==> s <= lo,
{
    let mut s: usize = 0;
    for i in 0..v.len()
        invariant
            s <= i <= v.len(),
            forall|j: int| s <= j < i ==> v[j] > 0,  // ◀ W2
            s > 0 ==> v[s - 1] <= 0,  // ◀ W2
    {
        if v[i] <= 0 {
            s = i + 1;
        }
    }
    s
}

} // verus!
