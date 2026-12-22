/* Guide for H157 (Pairwise forces sum to zero: momentum is conserved exactly).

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
  - From a terminal: `tools/check-file verus/hard/23_simulation_engine_kernels/H157_pairwise_forces_momentum/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H157` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no bodies, no forces).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, i32/i64, Vec and v@, spec fn,
proof fn, int arithmetic in spec code).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A cinema. A seat in row r brings a profit of p[r] cents (it may be negative), and 50 cents less in
// every fourth column: seat(a, c) is the profit of a seat in column c when a is the row's p[r].
spec fn seat(a: int, c: int) -> int {
    if c % 4 == 0 { a - 50 } else { a }
}

// The first m seats of row r.
spec fn row(p: Seq<i16>, r: int, m: int) -> int
    decreases m,
{
    if m <= 0 { 0 } else { row(p, r, m - 1) + seat(p[r] as int, m - 1) }
}

// A rectangle: the first m seats of each of the first k rows.
spec fn hall(p: Seq<i16>, k: int, m: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else { hall(p, k - 1, m) + row(p, k - 1, m) }
}

// Column c, over the first k rows.
spec fn column(p: Seq<i16>, k: int, c: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else { column(p, k - 1, c) + seat(p[k - 1] as int, c) }
}

// The bill for an order: s[i] is the price of item i, and packing costs 3 per item. Like many spec fns
// on sequences it peels off the LAST element.
spec fn bill(s: Seq<i64>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { bill(s.drop_last()) + s.last() + 3 }
}

// ==== Part R ==================================================================================

// R1 · a running total for a sum that is defined by recursion on the number of terms changes the GOAL
// LIST: `s == row(…, c)` must hold at c = 0 and be kept by each pass. The verifier unfolds row by one
// term itself. What does not change in the loop (here r) is forgotten too, so its range is restated.
fn r1_row_total(p: &Vec<i16>, r: usize, m: u32) -> (s: i64)
    requires
        r < p.len(),
    ensures
        s == row(p@, r as int, m as int),
{
    let mut s: i64 = 0;
    for c in 0..m
        invariant
            r < p.len(),  // ◀ R1
            s == row(p@, r as int, c as int),  // ◀ R1
            -(c * 40_000) <= s <= c * 40_000,
    {
        let a = p[r] as i64;
        s = s + if c % 4 == 0 { a - 50 } else { a };
        // ? assert(s == row(p@, r as int, c + 1));
    }
    s
}

// R2 · a running total of SIGNED terms needs a bound on both sides, or its next `+` may leave the type's
// range at either end (GOAL LIST). K is the largest absolute value of one term, and i * K, a variable
// times a literal, is linear, so the verifier keeps the bound without help.
fn r2_two_sided(p: &Vec<i16>) -> (t: i32)
    requires
        p.len() <= 1000,
{
    let mut t: i32 = 0;
    for i in 0..p.len()
        invariant
            p.len() <= 1000,
            -(i * 32_768) <= t,  // ◀ R2
            t <= i * 32_768,  // ◀ R2
    {
        t = t + p[i] as i32;
    }
    t
}

// R3 · a loop that builds a Vec by push keeps two invariants, both in the GOAL LIST: the length, which
// says where the next push lands, and "every entry pushed so far is right".
fn r3_doubled(p: &Vec<i16>) -> (w: Vec<i32>)
    ensures
        w.len() == p.len(),
        forall|j: int| 0 <= j < p.len() ==> #[trigger] w[j] == 2 * p[j],
{
    let mut w: Vec<i32> = Vec::new();
    for i in 0..p.len()
        invariant
            w.len() == i,  // ◀ R3
            forall|j: int| 0 <= j < i ==> #[trigger] w[j] == 2 * p[j],  // ◀ R3
    {
        w.push(2 * (p[i] as i32));
        // ? assert(w[i as int] == 2 * p[i as int]);
    }
    w
}

// R4 · a call of the lemma inside its own proof changes the CONTEXT: it is the induction hypothesis, the
// lemma's `ensures` for m - 1. `decreases m` makes the recursion legal. The verifier unfolds
// row(p, r, m) by one term by itself, because row(p, r, m) appears in the goal.
proof fn r4_row_bound(p: Seq<i16>, r: int, m: int)
    requires
        0 <= m,
    ensures
        row(p, r, m) >= -(m * 40_000),
    decreases m,
{
    // ? assert(m > 0 ==> row(p, r, m) == row(p, r, m - 1) + seat(p[r] as int, m - 1));
    // ? assert(row(p, r, m) >= -(m * 40_000));
    if m > 0 { r4_row_bound(p, r, m - 1); }  // ◀ R4
}

// R5 · a double sum over a rectangle has two sizes, and only one of them is the recursion. hall peels off
// rows, so one more ROW is one unfolding (CONTEXT, for free). One more COLUMN makes every row longer: that
// is a lemma, by induction on the rows.
proof fn r5_add_column(p: Seq<i16>, k: int, m: int)
    requires
        0 <= m,
    ensures
        hall(p, k, m + 1) == hall(p, k, m) + column(p, k, m),
    decreases k,
{
    // ? assert(k > 0 ==> hall(p, k, m) == hall(p, k - 1, m) + row(p, k - 1, m));
    // ? assert(hall(p, k, m + 1) == hall(p, k, m) + column(p, k, m));
    if k > 0 { r5_add_column(p, k - 1, m); }  // ◀ R5
}

// R6 · a loop that updates a `&mut` Vec in place splits it at i: entries before i are done, entries from i
// on are untouched, and both parts are compared with old(w), the Vec at the start of the function. The
// loop changes w, so the verifier forgets everything else about it, even its length (GOAL LIST).
fn r6_discount(w: &mut Vec<i64>)
    requires
        forall|j: int| 0 <= j < old(w).len() ==> #[trigger] old(w)[j] >= -4_000_000,
    ensures
        final(w).len() == old(w).len(),
        forall|j: int| 0 <= j < old(w).len() ==> #[trigger] final(w)[j] == old(w)[j] - 5,
{
    let n = w.len();
    for i in 0..n
        invariant
            n == old(w).len(),
            w.len() == n,  // ◀ R6
            forall|j: int| 0 <= j < n ==> #[trigger] old(w)[j] >= -4_000_000,  // ◀ R6
            forall|j: int| 0 <= j < i ==> #[trigger] w[j] == old(w)[j] - 5,  // ◀ R6
            forall|j: int| i <= j < n ==> #[trigger] w[j] == old(w)[j],  // ◀ R6
    {
        // ? assert(w[i as int] >= -4_000_000);
        let y = w[i] - 5;
        w.set(i, y);
        // ? assert(w[i as int] == old(w)[i as int] - 5);
    }
}

// R7 · `assert forall|j| A(j) implies B(j) by { … }` changes the CONTEXT: inside the braces j is one
// arbitrary index with A(j) known, and a lemma can be called for it; afterwards the forall is known. Here
// each w[j] is known exactly, as a row, but r6_discount wants a range for all of them.
fn r7_all_rows(p: &Vec<i16>, w: &mut Vec<i64>)
    requires
        old(w).len() == p.len(),
        forall|j: int| 0 <= j < p.len() ==> #[trigger] old(w)[j] == row(p@, j, 100),
    ensures
        final(w).len() == p.len(),
        forall|j: int| 0 <= j < p.len() ==> #[trigger] final(w)[j] == row(p@, j, 100) - 5,
{
    // ? assert(w.len() > 0 ==> w[0] == row(p@, 0, 100));
    // ? assert(w.len() > 0 ==> w[0] >= -4_000_000);
    proof {
        assert forall|j: int| 0 <= j < w.len() implies #[trigger] w[j] >= -4_000_000 by {
            r4_row_bound(p@, j, 100);  // ◀ R7
        }
    }
    r6_discount(w);
}

// R8 · s.take(k) is the sequence of the first k elements of s. To unfold a last-element spec fn on it, the
// verifier needs "the first k elements without the last one are the first k - 1", and at the end "the
// first s.len() elements are all of s". `=~=` compares element by element; then the equality is in the
// CONTEXT, also inside bill(…).
proof fn r8_one_more(s: Seq<i64>, k: int)
    requires
        0 < k <= s.len(),
    ensures
        bill(s.take(k)) == bill(s.take(k - 1)) + s[k - 1] + 3,
{
    assert(s.take(k).drop_last() =~= s.take(k - 1));  // ◀ R8
}

proof fn r8_all(s: Seq<i64>)
    requires
        bill(s.take(s.len() as int)) >= 1000,
    ensures
        bill(s) >= 1000,
{
    // ? assert(bill(s) >= 1000);
    assert(s.take(s.len() as int) =~= s);  // ◀ R8
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: a loop in a loop. t is the total of the rows that are finished, s that of the current row.
//   The inner loop does not change t or r, but it forgets that r < p.len() (R1).
//   After it, s is a whole row, so t grows by one unfolding of hall. Each total has its own bound (R2).
fn w1_hall_total(p: &Vec<i16>, m: u32) -> (t: i64)
    requires
        p.len() <= 1000,
        m <= 100,
    ensures
        t == hall(p@, p.len() as int, m as int),
{
    let mut t: i64 = 0;
    for r in 0..p.len()
        invariant
            p.len() <= 1000,
            m <= 100,
            t == hall(p@, r as int, m as int),  // ◀ W1
            -(r * 4_000_000) <= t <= r * 4_000_000,  // ◀ W1
    {
        let mut s: i64 = 0;
        for c in 0..m
            invariant
                r < p.len(),  // ◀ W1
                s == row(p@, r as int, c as int),  // ◀ W1
                -(c * 40_000) <= s <= c * 40_000,  // ◀ W1
        {
            let a = p[r] as i64;
            s = s + if c % 4 == 0 { a - 50 } else { a };
        }
        t = t + s;
    }
    t
}

// W2 · R4 + R8: two sequences that are related entry by entry, so their bills are related too. State it for
//   the first k entries, for every k; induction on k, with one `=~=` per sequence.
proof fn w2_every_item_cheaper(a: Seq<i64>, b: Seq<i64>, k: int)
    requires
        a.len() == b.len(),
        forall|j: int| 0 <= j < a.len() ==> #[trigger] b[j] == a[j] - 5,
        0 <= k <= a.len(),
    ensures
        bill(b.take(k)) == bill(a.take(k)) - 5 * k,
    decreases k,
{
    if k > 0 {
        w2_every_item_cheaper(a, b, k - 1);  // ◀ W2
        assert(a.take(k).drop_last() =~= a.take(k - 1));  // ◀ W2
        assert(b.take(k).drop_last() =~= b.take(k - 1));  // ◀ W2
        // ? assert(bill(b.take(k)) == bill(a.take(k)) - 5 * k);
    }
    // ? assert(bill(b) == bill(a) - 5 * a.len());
}

} // verus!
