/* Guide for H058 (0/1 knapsack in one array).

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
  - From a terminal: `tools/check-file verus/hard/09_graphs_and_dynamic_programming/H058_knapsack_01_one_row/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H058` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no weights, no knap).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn), the M037 constructs (Vec::new/push, for loops, loop isolation, widening) and
the H057 ones (a lemma call in a proof block as an overflow bound, a restated forall).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// top(p, q) is the larger of p and q.
pub open spec fn top(p: int, q: int) -> int {
    if p >= q { p } else { q }
}

// lane(s, i, k): a table with one row per prefix length i of s and one column per k >= 0. Row 0
// is all 0. Row i at column k is row i - 1 at k, or (for k >= 1) row i - 1 at k - 1 plus s[i - 1],
// whichever is larger. Each recursive call lowers i, which is why the measure is `decreases i`.
pub open spec fn lane(s: Seq<u32>, i: int, k: int) -> int
    decreases i,
{
    if i <= 0 {
        0
    } else if k < 1 {
        lane(s, i - 1, k)
    } else {
        top(lane(s, i - 1, k), lane(s, i - 1, k - 1) + s[i - 1])
    }
}

// ==== Part R ==================================================================================

// R1 · a bound lemma by induction on i, `decreases i`. Each recursive call adds the lemma's
// `ensures` at a smaller i to the CONTEXT; one call per pair that one level of lane mentions, the
// second only in the branch where lane mentions it (k >= 1). The `requires` matter too: s[i - 1]
// is bounded only when i - 1 is an index of s, so the lemma requires i <= s.len().
proof fn r1_lane_le(s: Seq<u32>, i: int, k: int)
    requires
        0 <= i <= s.len(),  // ◀ R1
        forall|j: int| 0 <= j < s.len() ==> s[j] <= 1000,
    ensures
        lane(s, i, k) <= i * 1000,
    decreases i,
{
    if i > 0 {
        // ? assert(lane(s, i - 1, k) <= (i - 1) * 1000);
        r1_lane_le(s, i - 1, k);  // ◀ R1
        if k >= 1 {
            r1_lane_le(s, i - 1, k - 1);  // ◀ R1
        }
        // ? r1_lane_le(s, i, k - 1);
    }
}

// R2 · a `&mut Vec` parameter and `t.set(k, x)`. In the contract `old(t)` is t on entry and
// `final(t)` is t on exit; in the body `t` is its current value (at the start, old(t)). `set`
// changes the CONTEXT: afterwards t@ is old t@ with entry k replaced by x, so t[k] == x, the
// length is the same, and every other entry is unchanged.
fn r2_set(t: &mut Vec<u64>, k: usize, x: u64)
    requires
        k < old(t).len(),
    ensures
        final(t).len() == old(t).len(),
        final(t)[k as int] == x,
        forall|j: int| 0 <= j < old(t).len() && j != k ==> final(t)[j] == old(t)[j],
{
    // ? assert(t[k as int] == old(t)[k as int]);
    t.set(k, x);  // ◀ R2
    // ? assert(t@ =~= old(t)@.update(k as int, x));
}

// R3 · a descending `while` loop: `while c > lo { c = c - 1; … }` with `decreases c`. Every exec
// loop must terminate, and `decreases c` adds the GOAL that c gets smaller each pass and stays
// >= 0. After the loop the verifier knows the invariant and the negated guard, c <= lo.
fn r3_countdown(n: usize, lo: usize) -> (c: usize)
    requires
        lo <= n,
    ensures
        c == lo,
{
    let mut c = n;
    while c > lo
        invariant
            lo <= c,  // ◀ R3
        decreases c,  // ◀ R3
    {
        c = c - 1;
    }
    // ? assert(c <= lo);
    c
}

// R4 · a split invariant for an in-place pass. A cursor c walks down; the invariant has two
// parts that change the GOAL LIST: the DONE part (entries c .. n hold the new values) and the
// UNTOUCHED part (entries 0 .. c still hold the old ones). The body reads an entry below the
// cursor, so the untouched part says what it is, and then writes entry c, which moves from the
// untouched part to the done part. Here: shift every entry up by one place.
fn r4_shift(t: &mut Vec<u64>)
    requires
        old(t).len() >= 1,
    ensures
        final(t).len() == old(t).len(),
        final(t)[0] == old(t)[0],
        forall|k: int| 1 <= k < old(t).len() ==> final(t)[k] == old(t)[k - 1],
{
    let n = t.len();
    let mut c = n;
    while c > 1
        invariant
            n == old(t).len(),
            1 <= c <= n,
            t.len() == n,
            forall|k: int| c <= k < n ==> t[k] == old(t)[k - 1],  // ◀ R4
            forall|k: int| 0 <= k < c ==> t[k] == old(t)[k],  // ◀ R4
        decreases c,
    {
        c = c - 1;
        // ? assert(t[c - 1] == old(t)[c - 1]);
        let x = t[c - 1];
        t.set(c, x);
    }
}

// bump(t, h) is a helper for R5 (not an entry): every entry h in, every entry h + 1 out.
fn bump(t: &mut Vec<u64>, h: u64)
    requires
        h < 1000,
        forall|k: int| 0 <= k < old(t).len() ==> old(t)[k] == h,
    ensures
        final(t).len() == old(t).len(),
        forall|k: int| 0 <= k < old(t).len() ==> final(t)[k] == h + 1,
{
    let n = t.len();
    for i in 0..n
        invariant
            h < 1000,
            n == old(t).len(),
            t.len() == n,
            forall|k: int| 0 <= k < i ==> t[k] == h + 1,
            forall|k: int| i <= k < n ==> t[k] == h,
    {
        t.set(i, h + 1);
    }
}

// R5 · one Vec updated in place by a call per pass: `vec![0; n]` gives n zeros (the start row),
// then `step(&mut t, i)` in a loop. The invariant says "t is level i" (its length and every
// entry); it is the call's `requires` (with old(t) the current t), and the call's `ensures`
// (with final(t) the new t) is the invariant for i + 1. Both lines change the GOAL LIST.
fn r5_levels(n: usize, m: u64) -> (t: Vec<u64>)
    requires
        m < 1000,
    ensures
        t.len() == n,
        forall|k: int| 0 <= k < n ==> t[k] == m,
{
    let mut t: Vec<u64> = vec![0; n];
    // ? assert(forall|k: int| 0 <= k < n ==> t[k] == 0);
    for i in 0..m
        invariant
            m < 1000,
            t.len() == n,  // ◀ R5
            forall|k: int| 0 <= k < n ==> t[k] == i,  // ◀ R5
    {
        bump(&mut t, i);
    }
    t
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4: one in-place pass of lane, row i in, row i + 1 out. The cursor walks down
// from n to 1; entry c needs row i at c and at c - 1, and c - 1 is below the cursor, so the
// untouched part says it is still row i. R1's bound at (i, c - 1), in a proof block, makes the
// `+` safe. Entry 0 is never written: lane's row i + 1 at k = 0 is row i at 0.
fn w1_lane_pass(s: &Vec<u32>, i: usize, t: &mut Vec<u64>)
    requires
        i < s.len() <= 1000,
        forall|j: int| 0 <= j < s.len() ==> s[j] <= 1000,
        old(t).len() >= 1,
        forall|k: int| 0 <= k < old(t).len() ==> old(t)[k] == lane(s@, i as int, k),
    ensures
        final(t).len() == old(t).len(),
        forall|k: int| 0 <= k < old(t).len() ==> final(t)[k] == lane(s@, i + 1, k),
{
    let n = t.len();
    let si = s[i];
    let mut c = n;
    while c > 1
        invariant
            i < s.len() <= 1000,  // ◀ W1
            forall|j: int| 0 <= j < s.len() ==> s[j] <= 1000,  // ◀ W1
            si == s[i as int],  // ◀ W1
            n == old(t).len(),
            1 <= c <= n,
            t.len() == n,
            forall|k: int| c <= k < n ==> t[k] == lane(s@, i + 1, k),  // ◀ W1
            forall|k: int| 0 <= k < c ==> t[k] == lane(s@, i as int, k),  // ◀ W1
        decreases c,
    {
        c = c - 1;
        let keep = t[c];
        // ? assert(t[c - 1] == lane(s@, i + 1, c - 1));
        proof { r1_lane_le(s@, i as int, c - 1); }  // ◀ W1
        let take = t[c - 1] + si as u64;
        t.set(c, if keep >= take { keep } else { take });
        // ? assert(t[c as int] == lane(s@, i + 1, c as int));
    }
}

} // verus!
