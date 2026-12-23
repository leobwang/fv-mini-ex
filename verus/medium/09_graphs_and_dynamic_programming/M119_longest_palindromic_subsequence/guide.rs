/* Guide for M119 (Longest palindromic subsequence (interval DP)).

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
  - From a terminal: `tools/check-file verus/medium/09_graphs_and_dynamic_programming/M119_longest_palindromic_subsequence/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M119` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy your problem.rs (or solution.rs), edit
    the copy and run `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no palindromes, no max).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64/usize, Vec and
v@, spec fn), loop isolation and "every entry pushed so far is right" (M037), a loop inside a loop
that restates the outer invariant (M116).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// stairs(k) = the number of ways to climb k stairs taking 1 or 2 at a time, mod 1000. It reads
// the two values before it, like a row that reads the two rows before it.
pub open spec fn stairs(k: int) -> int
    decreases k,
{
    if k <= 1 { 1 } else { (stairs(k - 1) + stairs(k - 2)) % 1000 }
}

// reach(k) = a score that grows by 2 at every multiple of 3. reach(k) <= k is true for k >= 0,
// but only an induction proves it.
pub open spec fn reach(k: int) -> int
    decreases k,
{
    if k <= 1 { 0 } else if k % 3 == 0 { reach(k - 2) + 2 } else { reach(k - 1) }
}

// ups(d, i, len) = how many mirror pairs of the window d[i], …, d[i+len-1] rise: pairs
// (d[i+k], d[i+len-1-k]) with the left one smaller. An interval recurrence: the window's value
// comes from the inner window, two shorter.
pub open spec fn ups(d: Seq<u8>, i: int, len: int) -> nat
    decreases len,
{
    if len <= 1 { 0 } else { ups(d, i + 1, len - 2) + if d[i] < d[i + len - 1] { 1nat } else { 0nat } }
}

// ==== Part R ==================================================================================

// R1 · `vec![x; n]` changes the CONTEXT: a Vec of length n with every entry x. A row of constants
// (the base row of a table) needs no loop; an empty Vec::new() would need one to reach that
// length (the first probe). The base cases of a recursive spec fn unfold by
// themselves, so "every entry is ups(d@, x, 0)" verifies with no step.
fn r1_vec(d: &Vec<u8>) -> (w: Vec<u64>)
    requires
        d.len() <= 1000,
    ensures
        w.len() == d.len() + 1,
        forall|x: int| 0 <= x < w.len() ==> #[trigger] w[x] == ups(d@, x, 0),
{
    let w: Vec<u64> = vec![0; d.len() + 1];
    // ? let w: Vec<u64> = Vec::new();
    // ? assert(w[0] == 0);
    // ? assert(ups(d@, 3, 1) == 0);
    w
}

// R2 · two rolling values change the GOAL LIST: the invariant describes both, shifted by the loop
// variable (x is the value two back, y the value one back). The body computes the new value from
// them, then rotates, `x = y; y = z;`, so at k + 1 the invariant holds again. Without the
// invariant on x, nothing is known about x.
fn r2_rolling(n: usize) -> (y: u32)
    requires
        1 <= n <= 1000,
    ensures
        y == stairs(n as int),
{
    let mut x: u32 = 1;
    let mut y: u32 = 1;
    for k in 2..n + 1
        invariant
            x == stairs(k - 2),  // ◀ R2
            y == stairs(k - 1),
    {
        let z = (x + y) % 1000;
        // ? assert(z == stairs(k as int));
        x = y;
        y = z;
    }
    y
}

// R3 · in a loop inside a loop, the outer loop's RANGE is forgotten too (loop isolation changes the
// CONTEXT): the inner body does not know 1 <= len <= n, which the outer `for` gave. An index such
// as d[i + len - 1] needs it, so the inner invariant restates it, with n == d.len().
fn r3_nested(d: &Vec<u8>)
    requires
        d.len() <= 1000,
{
    let n = d.len();
    for len in 1..n + 1
        invariant
            n == d.len(),
    {
        for i in 0..n - len + 1
            invariant
                n == d.len(),  // ◀ R3
                1 <= len <= n,  // ◀ R3
        {
            // ? assert(i + len <= n);
            let first = d[i];
            let last = d[i + len - 1];
        }
    }
}

// R4 · a bound carried in the invariant changes the GOAL LIST. reach(k) <= k needs induction, so
// the verifier does not know it; instead the loop proves the bound as it goes (x <= k - 2,
// y <= k - 1), and then x + 2 cannot overflow. The bound is in terms of k, a usize, so no cap
// in `requires` is needed for it.
fn r4_bound(n: usize) -> (y: u64)
    requires
        1 <= n <= 1000,
    ensures
        y == reach(n as int),
{
    // ? assert(reach(n as int) <= n);
    let mut x: u64 = 0;
    let mut y: u64 = 0;
    for k in 2..n + 1
        invariant
            x == reach(k - 2),
            y == reach(k - 1),
            x <= k - 2,  // ◀ R4
            y <= k - 1,  // ◀ R4
    {
        let z = if k % 3 == 0 { x + 2 } else { y };
        x = y;
        y = z;
    }
    y
}

// ==== Part W ==================================================================================

// W1 · R3 + R4 + M037's push loop: row len of the ups table, from row len - 2. Row len has one
// entry per window start, d.len() - len + 1 of them. The row invariant says each entry is right
// AND at most its window length (R4), so `+ 1` cannot overflow. The inner loop restates the
// range 2 <= len <= n (R3); d[i] is read before prev[i + 1], so nothing else gives it.
fn w1_next_row(d: &Vec<u8>, prev: &Vec<u64>, len: usize) -> (cur: Vec<u64>)
    requires
        2 <= len <= d.len(),
        prev.len() == d.len() - len + 3,
        forall|x: int| 0 <= x < prev.len() ==> #[trigger] prev[x] == ups(d@, x, len - 2) && prev[x] <= len - 2,
    ensures
        cur.len() == d.len() - len + 1,
        forall|x: int| 0 <= x < cur.len() ==> #[trigger] cur[x] == ups(d@, x, len as int) && cur[x] <= len,
{
    let n = d.len();
    let mut cur: Vec<u64> = Vec::new();
    for i in 0..n - len + 1
        invariant
            n == d.len(),
            2 <= len <= n,  // ◀ W1
            prev.len() == n - len + 3,
            forall|x: int| 0 <= x < n - len + 3 ==> #[trigger] prev[x] == ups(d@, x, len - 2) && prev[x] <= len - 2,  // ◀ W1
            cur.len() == i,
            forall|x: int| 0 <= x < i ==> #[trigger] cur[x] == ups(d@, x, len as int) && cur[x] <= len,  // ◀ W1
    {
        // ? assert(ups(d@, i as int, len as int) >= ups(d@, i + 1, len - 2));
        if d[i] < d[i + len - 1] {
            cur.push(prev[i + 1] + 1);
        } else {
            cur.push(prev[i + 1]);
        }
    }
    cur
}

// W2 · R1 + R2 + W1: ups of the whole of d. Rows 0 and 1 are constants (R1); one loop over the
// window length keeps the two rows before it, shifted by len (R2), and rotates them after W1
// builds the next row. After the loop the row kept last is row n, with one entry.
fn w2_all_lengths(d: &Vec<u8>) -> (t: u64)
    requires
        d.len() <= 1000,
    ensures
        t == ups(d@, 0, d.len() as int),
{
    let n = d.len();
    if n == 0 {
        return 0;
    }
    let mut prev2: Vec<u64> = vec![0; n + 1];
    let mut prev1: Vec<u64> = vec![0; n];
    for len in 2..n + 1
        invariant
            n == d.len(),
            prev2.len() == n - len + 3,
            prev1.len() == n - len + 2,
            forall|x: int| 0 <= x < n - len + 3 ==> #[trigger] prev2[x] == ups(d@, x, len - 2) && prev2[x] <= len - 2,
            forall|x: int| 0 <= x < n - len + 2 ==> #[trigger] prev1[x] == ups(d@, x, len - 1) && prev1[x] <= len - 1,  // ◀ W2
    {
        let cur = w1_next_row(d, &prev2, len);
        prev2 = prev1;
        prev1 = cur;
    }
    // ? assert(prev1.len() == 1);
    prev1[0]
}

} // verus!
