/* Guide for M120 (All-pairs shortest paths (Floyd-Warshall)).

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
  - From a terminal: `tools/check-file verus/medium/09_graphs_and_dynamic_programming/M120_floyd_warshall_layers/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M120` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no distances, no rounds over
pivots).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u64/usize, Vec and v@,
Vec::new and push, spec fn, recursive spec fns), loop isolation and "every entry pushed so far
is right" (M037), nested views t[x][k] and t.deep_view() (M109), loop_isolation(false) (M010).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// capped(p, q) = p + q, or u64::MAX when the sum reaches u64::MAX ("too big" absorbs).
pub open spec fn capped(p: u64, q: u64) -> u64 {
    if p + q >= u64::MAX { u64::MAX } else { (p + q) as u64 }
}

// lift(s, k, x) = entry x of the row s after k rounds. Round 0 is s itself; round k raises
// every entry to entry k - 1 of round k - 1 when that one is larger. Round k reads round k - 1
// only, so it can be computed into a fresh Vec from the previous round's Vec.
pub open spec fn lift(s: Seq<u64>, k: int, x: int) -> u64
    decreases k,
{
    if k <= 0 {
        s[x]
    } else if lift(s, k - 1, x) >= lift(s, k - 1, k - 1) {
        lift(s, k - 1, x)
    } else {
        lift(s, k - 1, k - 1)
    }
}

// bump(t, x, y) = entry (x, y) of the table t plus entry (0, y), capped.
pub open spec fn bump(t: Seq<Seq<u64>>, x: int, y: int) -> u64 {
    capped(t[x][y], t[0][y])
}

// ==== Part R ==================================================================================

// R1 · `#[verifier::loop_isolation(false)]` above a fn changes the CONTEXT inside its loops: a
// loop also sees every fact that held before it about variables it does not modify. Here the
// inner loop reads t, which no loop modifies, so it knows the `requires` on t's rows and the
// outer loop's i < t.len() with nothing restated.
#[verifier::loop_isolation(false)]  // ◀ R1
fn r1_has_zero(t: &Vec<Vec<u64>>, m: usize) -> (found: bool)
    requires
        forall|x: int| 0 <= x < t.len() ==> #[trigger] t[x]@.len() == m,
{
    let mut found = false;
    for i in 0..t.len() {
        for j in 0..m {
            // ? assert(i < t.len());
            if t[i][j] == 0 {
                found = true;
            }
        }
    }
    found
}

// R2 · `t.clone()` on a Vec<Vec<u64>> changes the CONTEXT: the copy has the same deep_view and
// the same entries t2[x][y], so a fact stated on t.deep_view() is a fact about t2 too. Its rows
// are new Vecs, though, so t2@ == t@ (an equality of Seqs of Vecs) is not known.
fn r2_copy(t: &Vec<Vec<u64>>) -> (t2: Vec<Vec<u64>>)
    ensures
        t2.deep_view() == t.deep_view(),
{
    let t2 = t.clone();
    // ? assert(t2@ == t@);
    // ? assert(forall|x: int, y: int| 0 <= x < t.len() && 0 <= y < t[x]@.len() ==> #[trigger] t2[x][y] == t[x][y]);
    t2
}

// R3 · a forall about row lengths, `forall|x| … ==> #[trigger] t[x].len() == m`, changes the
// CONTEXT only where its trigger appears. The exec read t[r][c] produces the term t[r]@ (and
// needs c < t[r]@.len()), not t[r].len(), so the fact never fires there. Asserting the trigger
// term at r fires it. Writing the fact with the trigger on the row, `#[trigger] t[x]@.len() == m`,
// fires it at the read itself (the exercise's invariants do that).
fn r3_entry(t: &Vec<Vec<u64>>, m: usize, r: usize, c: usize) -> u64
    requires
        r < t.len(),
        c < m,
        forall|x: int| 0 <= x < t.len() ==> #[trigger] t[x].len() == m,
{
    // ? assert(t[r as int]@.len() == m);
    assert(t[r as int].len() == m);  // ◀ R3
    t[r][c]
}

// R4 · a round loop that rebuilds a Vec changes the GOAL LIST: the round loop keeps "t is round
// k" (t[x] == lift(s@, k, x)); its body fills a fresh nt with round k + 1, read from t, and ends
// with `t = nt;`. After that assignment t's facts are nt's, so the round invariant holds at
// k + 1. lift at round k + 1 unfolds one level by itself (a recursive spec fn mentioned in an
// invariant), so the inner loop needs no assert.
#[verifier::loop_isolation(false)]
fn r4_lift(s: &Vec<u64>) -> (t: Vec<u64>)
    ensures
        t.len() == s.len(),
        forall|x: int| 0 <= x < s.len() ==> #[trigger] t[x] == lift(s@, s.len() as int, x),
{
    let n = s.len();
    let mut t: Vec<u64> = s.clone();
    // ? assert(t@ == s@);
    for k in 0..n
        invariant
            t.len() == n,
            forall|x: int| 0 <= x < n ==> #[trigger] t[x] == lift(s@, k as int, x),
    {
        let mut nt: Vec<u64> = Vec::new();
        for i in 0..n
            invariant
                nt.len() == i,
                forall|y: int| 0 <= y < i ==> #[trigger] nt[y] == lift(s@, k + 1, y),  // ◀ R4
        {
            let a = t[i];
            let b = t[k];
            if a >= b {
                nt.push(a);
            } else {
                nt.push(b);
            }
            // ? assert(nt[i as int] == lift(s@, k + 1, i as int));
        }
        t = nt;
        // ? assert(forall|x: int| 0 <= x < n ==> #[trigger] t[x] == lift(s@, k + 1, x));
    }
    t
}

// R5 · `a.saturating_add(b)` changes the GOAL LIST: it adds no overflow goal (an exec `a + b`
// on u64 does), and afterwards its result is known to be a + b when that is below 2^64, and
// u64::MAX otherwise. So u64::MAX absorbs: anything plus u64::MAX is u64::MAX.
fn r5_capped(a: u64, b: u64) -> (r: u64)
    ensures
        r == capped(a, b),
{
    // ? let bad: u64 = a + b;
    let r = a.saturating_add(b);
    // ? assert(b == u64::MAX ==> r == u64::MAX);
    r
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4 + R5: one fresh table nt from t, built row by row: nt[x][y] is t[x][y] plus
// t[0][y], capped. The row loop keeps nt's length, its rows' lengths (trigger on the row, R3) and
// its entries; the column loop keeps the row's length and its entries so far. loop_isolation(false)
// lets both loops read t's rows from the `requires`.
#[verifier::loop_isolation(false)]
fn w1_bump_table(t: &Vec<Vec<u64>>) -> (nt: Vec<Vec<u64>>)
    requires
        t.len() > 0,
        forall|x: int| 0 <= x < t.len() ==> #[trigger] t[x]@.len() == t.len(),
    ensures
        nt.len() == t.len(),
        forall|x: int| 0 <= x < t.len() ==> #[trigger] nt[x]@.len() == t.len(),
        forall|x: int, y: int| 0 <= x < t.len() && 0 <= y < t.len() ==> #[trigger] nt[x][y] == bump(t.deep_view(), x, y),
{
    let n = t.len();
    let mut nt: Vec<Vec<u64>> = Vec::new();
    for i in 0..n
        invariant
            nt.len() == i,
            forall|x: int| 0 <= x < i ==> #[trigger] nt[x]@.len() == n,  // ◀ W1
            forall|x: int, y: int| 0 <= x < i && 0 <= y < n ==> #[trigger] nt[x][y] == bump(t.deep_view(), x, y),  // ◀ W1
    {
        let mut row: Vec<u64> = Vec::new();
        for j in 0..n
            invariant
                row.len() == j,  // ◀ W1
                forall|y: int| 0 <= y < j ==> #[trigger] row[y] == bump(t.deep_view(), i as int, y),  // ◀ W1
        {
            row.push(t[i][j].saturating_add(t[0][j]));
        }
        nt.push(row);
    }
    nt
}

} // verus!
