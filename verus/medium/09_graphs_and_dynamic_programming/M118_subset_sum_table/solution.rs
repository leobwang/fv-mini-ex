// M118 | Subset-sum table | 15-20 min | 2D DP table, rows built by push, nested views t[x][k], borrowed row, nested loops, short-circuit guard, recursive recurrence spec
// GOAL
//   w lists item weights and s_max bounds the sums of interest. ss(w, i, s) says that some subset
//   of the first i items w[0], ..., w[i-1] weighs exactly s. The frozen spec is the recurrence:
//   ss(w, 0, s) = (s == 0), and for i >= 1, ss(w, i, s) = ss(w, i-1, s) || (w[i-1] <= s &&
//   ss(w, i-1, s - w[i-1])) (leave item i-1 out, or put it in). That it means "some subset" is
//   stated in words only. Build the whole table bottom-up: t has w.len() + 1 rows, each of length
//   s_max + 1, and t[x][k] == ss(w@, x, k) for every row x <= w.len() and every sum k <= s_max.
//   The cap s_max <= 100_000 keeps the exec s_max + 1 from overflowing. The cap w.len() <= 1_000
//   only bounds the input: the proof never uses it (t.len() == i + 1 is spec arithmetic).
//
// GUIDE
//   Entries R1–R4 and W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.
//   To try a checkpoint, copy this file, edit the copy and run `tools/check-file <copy>`.

use vstd::prelude::*;

verus! {

/* SKELETON · subset_sum_table
  1. Row 0: first = vec![false; s_max + 1], then set entry 0 to true (R1). Start the table
     t: Vec<Vec<bool>> with Vec::new() and push first.                                    R1 R2
  2. One loop for i in 0..w.len(): its body builds row i + 1 from row i and pushes it. Its
     invariants (R2):
       s_max <= 100_000                       restated (loop isolation), for `s_max + 1`
       t.len() == i + 1                       where the next row lands
       every row so far has length s_max + 1: forall|x: int| 0 <= x <= i ==> …
       every entry so far is right:           forall|x: int, k: int| … ==> #[trigger] t[x][k] == …
                                                                                              R2
  3. Row i + 1: read wi = w[i], borrow the previous row prev = &t[i], and build row with
     for s in 0..s_max + 1, pushing "item i left out, or put in", both read from prev. Guard the
     second read so that s - wi cannot underflow (R4). Then push row onto t.            R3 R4 W1
  4. Row-loop invariants. The inner loop forgets what the outer loop knows, so restate what its
     body reads (R3): wi == w[i as int], prev's length, and prev's entries (row i, as the outer
     entries invariant states it). Then row.len() == s, and row's entries so far are right (W1).
                                                                                          R3 W1
  Checkpoints. Without the `set` of step 1: "invariant not satisfied before loop" on the outer
  entries invariant. Without s_max restated in step 2: "possible arithmetic underflow/overflow"
  on `s_max + 1` of the row loop. Without the row-length invariant of step 2: "postcondition not
  satisfied" on the row-length clause, and "invariant not satisfied before loop" on prev's
  length. Without prev's length in step 4: "precondition not satisfied" on both reads of prev.
  Without prev's entries, or without wi == w[i as int], in step 4: "invariant not satisfied at
  end of loop body" on row's entries invariant.
  Optional, also measured: guard second (prev[s - wi] && wi <= s) in step 3: "possible
  arithmetic underflow/overflow" on `s - wi`. Without row.len() == s in step 4: "invariant not
  satisfied at end of loop body" on row's entries invariant and on the outer row-length
  invariant.
*/
// BEGIN SPEC
spec fn ss(w: Seq<usize>, i: int, s: int) -> bool
    decreases i,
{
    if i <= 0 {
        s == 0
    } else {
        ss(w, i - 1, s) || (w[i - 1] <= s && ss(w, i - 1, s - w[i - 1]))
    }
}

fn subset_sum_table(w: &Vec<usize>, s_max: usize) -> (t: Vec<Vec<bool>>)
    requires
        w.len() <= 1_000,
        s_max <= 100_000,
    ensures
        t.len() == w.len() + 1,
        forall|x: int| 0 <= x <= w.len() ==> #[trigger] t[x].len() == s_max + 1,
        forall|x: int, k: int| 0 <= x <= w.len() && 0 <= k <= s_max ==> #[trigger] t[x][k] == ss(w@, x, k),
// END SPEC
{
    let mut first: Vec<bool> = vec![false; s_max + 1];
    first.set(0, true);
    let mut t: Vec<Vec<bool>> = Vec::new();
    t.push(first);
    for i in 0..w.len()
        invariant
            s_max <= 100_000,
            t.len() == i + 1,
            forall|x: int| 0 <= x <= i ==> #[trigger] t[x].len() == s_max + 1,
            forall|x: int, k: int| 0 <= x <= i && 0 <= k <= s_max ==> #[trigger] t[x][k] == ss(w@, x, k),
    {
        let wi = w[i];
        let prev = &t[i];
        let mut row: Vec<bool> = Vec::new();
        for s in 0..s_max + 1
            invariant
                // WHY: the row loop sees none of the outer facts; these are what its body reads.
                wi == w[i as int],
                prev.len() == s_max + 1,
                forall|k: int| 0 <= k <= s_max ==> #[trigger] prev[k] == ss(w@, i as int, k),
                row.len() == s,
                forall|k: int| 0 <= k < s ==> #[trigger] row[k] == ss(w@, i + 1, k),
        {
            // WHY: `wi <= s` first, so `s - wi` is only computed when it cannot underflow.
            let b = prev[s] || (wi <= s && prev[s - wi]);
            row.push(b);
        }
        t.push(row);
    }
    t
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Row 0 is all false except entry 0 (R1). Every later row is built from the row above it, exactly
    like W1's next row, and pushed whole onto t (R2).
H2. Outer invariants (R2): s_max <= 100_000 restated, t.len() == i + 1, every row has length
    s_max + 1, every entry t[x][k] for x <= i is ss(w@, x, k). The row loop forgets all of that, so
    restate what it reads (R3): wi, prev's length and prev's entries. The new entry is
    prev[s] || (wi <= s && prev[s - wi]), with the guard first (R4).
H3. outer invariant s_max <= 100_000, t.len() == i + 1,
        forall|x: int| 0 <= x <= i ==> #[trigger] t[x].len() == s_max + 1,
        forall|x: int, k: int| 0 <= x <= i && 0 <= k <= s_max ==> #[trigger] t[x][k] == ss(w@, x, k),
    body: let wi = w[i]; let prev = &t[i]; let mut row: Vec<bool> = Vec::new();
      for s in 0..s_max + 1
        invariant wi == w[i as int], prev.len() == s_max + 1,
          forall|k: int| 0 <= k <= s_max ==> #[trigger] prev[k] == ss(w@, i as int, k),
          row.len() == s, forall|k: int| 0 <= k < s ==> #[trigger] row[k] == ss(w@, i + 1, k),
      { let b = prev[s] || (wi <= s && prev[s - wi]); row.push(b); }
      t.push(row);
*/
