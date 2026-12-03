/* Guide for H057 (LCS length by DP).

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
  - From a terminal: `tools/check-file verus/hard/09_graphs_and_dynamic_programming/H057_lcs_dp/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H057` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sequences, no lcs).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn), and the M037 constructs: Vec::new/push, for loops, loop isolation, widening.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// top(p, q) is the larger of p and q.
pub open spec fn top(p: nat, q: nat) -> nat {
    if p >= q { p } else { q }
}

// stairs(i, j): a table entry defined from the entry above it, stairs(i - 1, j), and the entry to
// its left, stairs(i, j - 1). Row 0 and column 0 are 0. Each recursive call lowers i + j, which is
// why the measure is `decreases i + j`. Subtraction on nat gives an int: cast it back, (i - 1) as nat.
pub open spec fn stairs(i: nat, j: nat) -> nat
    decreases i + j,
{
    if i == 0 || j == 0 {
        0
    } else {
        top(stairs((i - 1) as nat, j), stairs(i, (j - 1) as nat)) + 1
    }
}

// ==== Part R ==================================================================================

// R1 · a `proof fn` with `decreases i + j` that calls itself on smaller argument pairs is an
// induction over two arguments. A recursive call adds its `ensures` at the smaller pair to the
// CONTEXT (the induction hypothesis there) and adds one goal: the pair is smaller by i + j.
// Verus unfolds stairs(i, j) one level by itself, but a bound on stairs needs the hypothesis at
// every pair that one level mentions.
proof fn r1_stairs_le(i: nat, j: nat)
    ensures
        stairs(i, j) <= i + j,
    decreases i + j,
{
    if i > 0 && j > 0 {
        // ? assert(stairs(i, j) == top(stairs((i - 1) as nat, j), stairs(i, (j - 1) as nat)) + 1);
        // ? assert(stairs((i - 1) as nat, j) <= i - 1 + j);
        r1_stairs_le((i - 1) as nat, j);  // ◀ R1
        r1_stairs_le(i, (j - 1) as nat);  // ◀ R1
        // ? r1_stairs_le((i - 1) as nat, j + 1);
    }
}

// R2 · a row built by push from index 1, reading back the entry it pushed last. The first entry
// is pushed before the loop; then `w.len() == j` says where the next push lands, and the
// "every entry so far" invariant says what w[j - 1] is when the body reads it. Both change the
// GOAL LIST (each must hold before the loop and be kept by a pass).
fn r2_row(n: usize) -> (w: Vec<u64>)
    requires
        n < 1000,
    ensures
        w.len() == n + 1,
        forall|k: int| 0 <= k <= n ==> w[k] == k,
{
    let mut w: Vec<u64> = Vec::new();
    w.push(0);
    for j in 1..n + 1
        invariant
            w.len() == j,  // ◀ R2
            forall|k: int| 0 <= k < j ==> w[k] == k,  // ◀ R2
    {
        let last = w[j - 1];
        w.push(last + 1);
    }
    w
}

// R3 · an input Vec's forall restated next to its length: loop isolation applies to quantified
// facts too, so the `requires`' forall over p's entries is NOT known inside the loop, and neither
// is p.len(). Restate both in the invariant; they hold trivially before the loop (p never changes).
fn r3_restate(p: &Vec<u64>, n: usize) -> (x: u64)
    requires
        p.len() == n,
        forall|k: int| 0 <= k < n ==> p[k] <= 9,
    ensures
        x <= 9,
{
    let mut x: u64 = 0;
    for j in 0..n
        invariant
            p.len() == n,  // ◀ R3
            forall|k: int| 0 <= k < n ==> p[k] <= 9,  // ◀ R3
            x <= 9,
    {
        x = p[j];
    }
    x
}

// R4 · `proof { lemma(args); }` inside an exec fn changes the CONTEXT: the lemma's `ensures` at
// those arguments become known for the exec code after it. Here it is a bound, and the bound
// discharges the overflow goal of `x + 1`.
fn r4_next(x: u64, i: u32, j: u32) -> (y: u64)
    requires
        x == stairs(i as nat, j as nat),
    ensures
        y == x + 1,
{
    // ? assert(x <= i + j);
    proof { r1_stairs_le(i as nat, j as nat); }  // ◀ R4
    x + 1
}

// raise(r, i) is a helper for R5 (not an entry): row i - 1 (all entries i - 1) in, row i out.
fn raise(r: &Vec<u64>, i: usize) -> (out: Vec<u64>)
    requires
        1 <= i < 1000,
        forall|k: int| 0 <= k < r.len() ==> r[k] == i - 1,
    ensures
        out.len() == r.len(),
        forall|k: int| 0 <= k < r.len() ==> out[k] == i,
{
    let mut out: Vec<u64> = Vec::new();
    for j in 0..r.len()
        invariant
            1 <= i < 1000,
            forall|k: int| 0 <= k < r.len() ==> r[k] == i - 1,
            out.len() == j,
            forall|k: int| 0 <= k < j ==> out[k] == i,
    {
        out.push(r[j] + 1);
    }
    out
}

// R5 · rolling rows: `row = step(&row, i);` replaces the whole Vec by a call's result. The loop
// runs i over 1..m + 1, and its invariant says "row is row i - 1" (the length and every entry).
// The call's `requires` is that invariant; its `ensures` is the invariant for i + 1. After the
// loop i is m + 1, so row is row m.
fn r5_levels(start: Vec<u64>, m: usize) -> (row: Vec<u64>)
    requires
        m < 999,
        forall|k: int| 0 <= k < start.len() ==> start[k] == 0,
    ensures
        row.len() == start.len(),
        forall|k: int| 0 <= k < start.len() ==> row[k] == m,
{
    let mut row = start;
    for i in 1..m + 1
        invariant
            m < 999,
            row.len() == start.len(),  // ◀ R5
            forall|k: int| 0 <= k < start.len() ==> row[k] == i - 1,  // ◀ R5
    {
        row = raise(&row, i);
    }
    row
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: row i of stairs from row i - 1. The entry above is prev[j], the entry to the
// left is the one just pushed, cur[j - 1]; R1's bound at both, via R4, makes `+ 1` safe.
fn w1_stairs_row(prev: &Vec<u64>, i: usize) -> (cur: Vec<u64>)
    requires
        1 <= i <= 1000, 1 <= prev.len() <= 1000,
        forall|k: int| 0 <= k < prev.len() ==> prev[k] == stairs((i - 1) as nat, k as nat),
    ensures
        cur.len() == prev.len(),
        forall|k: int| 0 <= k < prev.len() ==> cur[k] == stairs(i as nat, k as nat),
{
    let mut cur: Vec<u64> = Vec::new();
    cur.push(0);
    for j in 1..prev.len()
        invariant
            1 <= i <= 1000, 1 <= prev.len() <= 1000,  // ◀ W1
            forall|k: int| 0 <= k < prev.len() ==> prev[k] == stairs((i - 1) as nat, k as nat),  // ◀ W1
            cur.len() == j,  // ◀ W1
            forall|k: int| 0 <= k < j ==> cur[k] == stairs(i as nat, k as nat),  // ◀ W1
    {
        let up = prev[j];
        let left = cur[j - 1];
        let big = if up >= left { up } else { left };
        // ? assert(big == top(up as nat, left as nat));
        proof {
            r1_stairs_le((i - 1) as nat, j as nat);  // ◀ W1
            r1_stairs_le(i as nat, (j - 1) as nat);  // ◀ W1
        }
        cur.push(big + 1);
    }
    cur
}

} // verus!
