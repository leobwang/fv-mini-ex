/* Guide for M118 (Subset-sum table).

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
  - From a terminal: `tools/check-file verus/medium/09_graphs_and_dynamic_programming/M118_subset_sum_table/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M118` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no weights, no subset sums).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64/usize, Vec and v@,
Vec::new, push and vec![x; n], spec fn, recursive spec fns), v.set (E025), `&&` as a guard (E020),
loop isolation and "every entry pushed so far is right" (M037), nested views t[x]@, t[x][k] and
invariants over every row and entry (M109), a loop inside a loop (M110, M116). R1, R2 and R4
repeat these briefly, on this problem's objects.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// par(i, k) = entry k of row i of Pascal's triangle, taken mod 2 (true = odd). Row 0 is
// true, false, false, ...; each later entry is the entry above it XOR the entry above-left
// (`!=` on bool is XOR). Like a DP table, row i is defined from row i - 1 only.
pub open spec fn par(i: int, k: int) -> bool
    decreases i,
{
    if i <= 0 {
        k == 0
    } else {
        par(i - 1, k) != (k >= 1 && par(i - 1, k - 1))
    }
}

// ==== Part R ==================================================================================

// R1 · `vec![x; n]` and `r.set(j, y)` change the CONTEXT: vec! gives length n and every entry x;
// set changes entry j only (it needs j < r.len()). Together they build a row that is x everywhere
// except one entry.
fn r1_first_row(n: usize) -> (r: Vec<bool>)
    requires
        1 <= n,
    ensures
        r.len() == n,
        forall|k: int| 0 <= k < n ==> #[trigger] r[k] == par(0, k),
{
    let mut r: Vec<bool> = vec![false; n];
    // ? assert(r[0]);
    r.set(0, true);  // ◀ R1
    r
}

// R2 · a table t: Vec<Vec<u64>> built by pushing whole rows changes the GOAL LIST: its loop keeps
// "every row so far has the right length" and "every entry so far is right". In spec code t[x][k]
// reads entry k of row x (it is t@[x]@[k]); a forall over two indices takes t[x][k] as its
// trigger. `t.push(row)` adds row as t[i] and leaves the earlier rows unchanged.
fn r2_table(n: usize, m: usize) -> (t: Vec<Vec<u64>>)
    ensures
        t.len() == n,
        forall|x: int| 0 <= x < n ==> #[trigger] t[x].len() == m,
        forall|x: int, k: int| 0 <= x < n && 0 <= k < m ==> #[trigger] t[x][k] == x,
{
    let mut t: Vec<Vec<u64>> = Vec::new();
    for i in 0..n
        invariant
            t.len() == i,
            forall|x: int| 0 <= x < i ==> #[trigger] t[x].len() == m,  // ◀ R2
            forall|x: int, k: int| 0 <= x < i && 0 <= k < m ==> #[trigger] t[x][k] == x,  // ◀ R2
    {
        let row: Vec<u64> = vec![i as u64; m];
        t.push(row);
        // ? assert(t[i as int].len() == m);
    }
    t
}

// R3 · `let prev = &t[i];` borrows row i without copying it: it needs i < t.len(), and then
// prev@ == t[i]@ is known. A loop that reads prev forgets that link and everything else known
// before it (loop isolation), so the facts its body needs about prev go into its invariant. After
// the loop the link is known again (t and prev did not change).
fn r3_row_plus_one(t: &Vec<Vec<u32>>, i: usize, m: usize) -> (r: Vec<u64>)
    requires
        i < t.len(),
        t[i as int].len() == m,
    ensures
        r.len() == m,
        forall|k: int| 0 <= k < m ==> #[trigger] r[k] == t[i as int][k] + 1,
{
    let prev = &t[i];
    // ? assert(prev.len() == m);
    let mut r: Vec<u64> = Vec::new();
    for s in 0..m
        invariant
            prev.len() == m,  // ◀ R3
            r.len() == s,
            forall|k: int| 0 <= k < s ==> #[trigger] r[k] == prev[k] + 1,
    {
        // ? assert(prev@ == t[i as int]@);
        r.push(prev[s] as u64 + 1);
    }
    r
}

// R4 · `A && B` in exec code changes the CONTEXT of B: B is evaluated, and its goals are checked,
// knowing A. So `s >= 1 && prev[s - 1]` never computes s - 1 at s == 0; the other order does.
fn r4_guarded_read(prev: &Vec<bool>, s: usize) -> (b: bool)
    requires
        s < prev.len(),
    ensures
        b == (s >= 1 && prev[s - 1]),
{
    // ? let bad = prev[s - 1] && s >= 1;
    s >= 1 && prev[s - 1]
}

// ==== Part W ==================================================================================

// W1 · R3 + R4: the next row of par from the previous one. The loop restates what it reads about
// prev (R3), guards the read of prev[s - 1] (R4), and keeps "every entry pushed so far is right".
// par(i + 1, s) unfolds one level by itself, to par(i, s) and par(i, s - 1).
fn w1_next_row(prev: &Vec<bool>, i: usize) -> (r: Vec<bool>)
    requires
        forall|k: int| 0 <= k < prev.len() ==> #[trigger] prev[k] == par(i as int, k),
    ensures
        r.len() == prev.len(),
        forall|k: int| 0 <= k < prev.len() ==> #[trigger] r[k] == par(i + 1, k),
{
    let mut r: Vec<bool> = Vec::new();
    for s in 0..prev.len()
        invariant
            forall|k: int| 0 <= k < prev.len() ==> #[trigger] prev[k] == par(i as int, k),  // ◀ W1
            r.len() == s,
            forall|k: int| 0 <= k < s ==> #[trigger] r[k] == par(i + 1, k),  // ◀ W1
    {
        let b = prev[s] != (s >= 1 && prev[s - 1]);
        r.push(b);
        // ? assert(r[s as int] == par(i + 1, s as int));
    }
    r
}

} // verus!
