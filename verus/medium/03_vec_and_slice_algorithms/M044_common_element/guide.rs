/* Guide for M044 (Common element of sorted Vecs).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M044_common_element/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M044` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no common values).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u64/usize, Vec and v@,
spec fn, forall/exists).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// ascending(s): s never goes down. A quantifier over TWO indices x <= y; the verifier uses an
// instance of it when it sees the terms s[x] and s[y].
pub open spec fn ascending(s: Seq<u64>) -> bool {
    forall|x: int, y: int| 0 <= x <= y < s.len() ==> s[x] <= s[y]
}

// ==== Part R ==================================================================================

// R1 · two indices in one `while` loop: the guard `i < n && j < m`, the invariant `i <= n, j <= m`
// and `decreases (n - i) + (m - j)` change the GOAL LIST. Each pass moves ONE index, so neither
// n - i nor m - j shrinks every time, but their sum does. After the loop the negated guard and the
// invariant give "one index reached its end": i == n || j == m.
fn r1_walk(n: usize, m: usize) -> (r: (usize, usize))
    ensures
        r.0 == n || r.1 == m,
{
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < n && j < m
        invariant
            i <= n, j <= m,  // ◀ R1
        decreases (n - i) + (m - j),  // ◀ R1
    {
        // ? assert(i < n && j < m);
        if i <= j {
            i = i + 1;
        } else {
            j = j + 1;
        }
    }
    // ? assert(i == n || j == m);
    (i, j)
}

// R2 · inside a loop the function's `requires` are NOT known (loop isolation), and that includes a
// predicate about an input such as ascending(v@), even though v never changes. Restating it in the
// invariant changes the CONTEXT of the body: here it is what makes `v[last] - v[i]` safe.
fn r2_gap_to_last(v: &Vec<u64>) -> (small: bool)
    requires
        ascending(v@),
{
    for i in 0..v.len()
        invariant
            ascending(v@),  // ◀ R2
    {
        // ? assert(v[i as int] <= v[v.len() - 1]);
        let d: u64 = v[v.len() - 1] - v[i];
        if d > 100 {
            return false;
        }
    }
    true
}

// R3 · an invariant over PAIRS of indices, `forall|p: int, q: int| … && (p < i || q < j) ==> R(p, q)`,
// changes the GOAL LIST: it records the pairs already ruled out, an L-shaped region of the
// a.len() × b.len() grid. Moving i past row i is allowed once R(i, q) holds for EVERY q (here
// because a[i] == 0); moving j past column j once R(p, j) holds for every p. When the loop stops,
// i == a.len() or j == b.len(), and the region is the whole grid.
fn r3_zero_in_each_pair(a: &Vec<u64>, b: &Vec<u64>) -> (all: bool)
    ensures
        all <==> forall|p: int, q: int| 0 <= p < a.len() && 0 <= q < b.len() ==> a[p] == 0 || b[q] == 0,
{
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < a.len() && j < b.len()
        invariant
            forall|p: int, q: int| 0 <= p < a.len() && 0 <= q < b.len() && (p < i || q < j) ==> (a[p] == 0 || b[q] == 0),  // ◀ R3
        decreases (a.len() - i) + (b.len() - j),
    {
        if a[i] == 0 {
            // ? assert(forall|q: int| 0 <= q < b.len() ==> a[i as int] == 0 || b[q] == 0);
            i = i + 1;
        } else if b[j] == 0 {
            j = j + 1;
        } else {
            return false;
        }
    }
    true
}

// R4 · a goal `exists|x: int, y: int| P(x, y)` is proved by WITNESSES: values of x and y that make
// P true. The verifier tries the terms it has seen (any s[..] and t[..] in the context). When the
// right ones never occur, an assert that mentions them changes the CONTEXT: here `s[k] == t[k]`
// brings in s[k] and t[k], and (k, k) is the witness. In exec code, `return true` right after an
// `if a[i] == b[j]` test has its witnesses at hand: the test mentioned a[i] and b[j].
proof fn r4_witness(s: Seq<u64>, t: Seq<u64>, k: int)
    requires
        0 <= k < s.len(),
        k < t.len(),
        forall|x: int| 0 <= x < s.len() && x < t.len() ==> s[x] == t[x],
    ensures
        exists|x: int, y: int| 0 <= x < s.len() && 0 <= y < t.len() && s[x] == t[y],
{
    assert(s[k] == t[k]);  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: is every element of a at most every element of b? b is ascending, so b[0] is its
// smallest: a[i] <= b[0] rules out the whole row i at once (a[i] <= b[0] <= b[q], R2's restated
// fact). The invariant is a region of pairs (R3) that grows one row per pass.
fn w1_all_below(a: &Vec<u64>, b: &Vec<u64>) -> (below: bool)
    requires
        ascending(b@),
        b.len() > 0,
    ensures
        below <==> forall|p: int, q: int| 0 <= p < a.len() && 0 <= q < b.len() ==> a[p] <= b[q],
{
    for i in 0..a.len()
        invariant
            ascending(b@),  // ◀ W1
            b.len() > 0,
            forall|p: int, q: int| 0 <= p < i && 0 <= q < b.len() ==> a[p] <= b[q],  // ◀ W1
    {
        // ? assert(a[i as int] <= b[0]);
        if a[i] > b[0] {
            return false;
        }
        // ? assert(forall|q: int| 0 <= q < b.len() ==> a[i as int] <= b[q]);
    }
    true
}

} // verus!
