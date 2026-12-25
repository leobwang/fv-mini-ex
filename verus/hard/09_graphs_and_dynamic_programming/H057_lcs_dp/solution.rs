// H057 | LCS length by DP | 45-90 min | recursive spec on prefixes, decreases i + j, rolling rows, table invariant
// GOAL
//   lcs(a, b, i, j) is the length of a longest common subsequence of a[..i] and b[..j] (spec below).
//   Compute lcs(a@, b@, a.len(), b.len()) bottom-up, keeping only two rows of the DP table at a time
//   (O(b.len()) memory): row i is computed from row i - 1, which is then dropped.
//   The check does not see the memory: a body that keeps all rows passes too.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used (it also plans
//   the two milestones, where most of the work is).

use vstd::prelude::*;

verus! {

/* SKELETON · lcs_len
  Most of the work is in the two milestones below lcs_len. Do them first.
  A. lemma_lcs_le: lcs(a, b, i, j) <= i, by induction over two arguments (R1).
     1. If i > 0 && j > 0, call the lemma itself on every smaller argument pair that one level of
        lcs's definition mentions (R1). `decreases i + j` accepts each call. Base case: nothing.
  B. next_row: row i - 1 in (prev), row i out (cur).
     1. A new Vec cur, then push the column-0 entry 0 (lcs(.., i, 0) == 0).                    R2
     2. One loop: for j in 1..b.len() + 1.                                                    R2
     3. Invariants. The `requires` are not known inside the loop, so restate them (R3):
          1 <= i <= a.len(), prev.len() == b.len() + 1     restated from `requires`              R3
          prev is row i - 1: the forall of `requires`, word for word                           R3
          cur.len() == j                                   where the next push lands             R2
          cur so far is row i:  forall|k: int| 0 <= k < j ==> cur[k] == …                      R2
            (the second `ensures`, with the bound b.len() replaced by j and <= by <)
     4. Body: follow lcs's definition at (i, j); Verus unfolds lcs one level by itself (R1). On
        a match, push prev[j - 1] + 1, after calling lemma_lcs_le in a proof block at the pair
        that entry stands for, so that `+ 1` cannot overflow (R4). Otherwise push the larger of
        prev[j] (above) and cur[j - 1] (left), with an exec if-else.
  C. lcs_len itself.
     1. Row 0: b.len() + 1 zeros, pushed by a for loop with the invariants of R2 (length, and
        every entry so far is lcs(a@, b@, 0, k)).                                            R2
     2. Rolling rows: for i in 1..a.len() + 1 { prev = next_row(a, b, &prev, i); }           R5
          invariant prev.len() == b.len() + 1, and prev is row i - 1 (a forall, shape of
          next_row's `requires`)                                                             R5
     3. After the loop i is a.len() + 1, so prev is row a.len(): return prev[b.len()].
  Checkpoints. In lemma_lcs_le, without any one of the three recursive calls: "postcondition not
  satisfied" on `ensures lcs(a, b, i, j) <= i`. In next_row: without the lemma_lcs_le call,
  "possible arithmetic underflow/overflow" on `prev[j - 1] + 1`; without prev's restated forall,
  that overflow and "invariant not satisfied at end of loop body" on cur's invariant; without the
  restated `1 <= i <= a.len()`, "precondition not satisfied" on `a[i - 1]` and an underflow on
  `i - 1`; without `cur.len() == j`, "postcondition not satisfied" on `cur.len() == b.len() + 1`,
  "invariant not satisfied at end of loop body" on cur's invariant and "precondition not
  satisfied" on `cur[j - 1]`. In lcs_len: without the row invariant of the outer loop,
  "precondition not satisfied" on the next_row call and "postcondition not satisfied" on
  `ensures r == …`; without the row-0 entries invariant, "invariant not satisfied before loop" on
  the outer loop's row invariant.
*/
// BEGIN SPEC
spec fn max(x: nat, y: nat) -> nat {
    if x >= y { x } else { y }
}

spec fn lcs(a: Seq<u8>, b: Seq<u8>, i: nat, j: nat) -> nat
    decreases i + j,
{
    if i == 0 || j == 0 {
        0
    } else if a[i - 1] == b[j - 1] {
        lcs(a, b, (i - 1) as nat, (j - 1) as nat) + 1
    } else {
        max(lcs(a, b, (i - 1) as nat, j), lcs(a, b, i, (j - 1) as nat))
    }
}

fn lcs_len(a: &Vec<u8>, b: &Vec<u8>) -> (r: u64)
    requires a.len() <= 1_000_000, b.len() <= 1_000_000,
    ensures r == lcs(a@, b@, a.len() as nat, b.len() as nat),
// END SPEC
{
    let mut prev: Vec<u64> = Vec::new();
    for j in 0..b.len() + 1
        invariant
            prev.len() == j,
            forall|k: int| 0 <= k < j ==> #[trigger] prev[k] == lcs(a@, b@, 0, k as nat),
    {
        prev.push(0);
    }
    for i in 1..a.len() + 1
        invariant
            prev.len() == b.len() + 1,
            forall|k: int| 0 <= k <= b.len() ==>
                #[trigger] prev[k] == lcs(a@, b@, (i - 1) as nat, k as nat),
    {
        prev = next_row(a, b, &prev, i);
    }
    prev[b.len()]
}

// MILESTONE (optional: change or delete)
// Needed so that `prev[j - 1] + 1` cannot overflow.
proof fn lemma_lcs_le(a: Seq<u8>, b: Seq<u8>, i: nat, j: nat)
    ensures lcs(a, b, i, j) <= i,
    decreases i + j,
{
    if i > 0 && j > 0 {
        lemma_lcs_le(a, b, (i - 1) as nat, (j - 1) as nat);
        lemma_lcs_le(a, b, (i - 1) as nat, j);
        lemma_lcs_le(a, b, i, (j - 1) as nat);
    }
}

// MILESTONE (optional: change or delete)
// One DP step: row i - 1 in, row i out.
fn next_row(a: &Vec<u8>, b: &Vec<u8>, prev: &Vec<u64>, i: usize) -> (cur: Vec<u64>)
    requires
        1 <= i <= a.len(), prev.len() == b.len() + 1,
        forall|j: int| 0 <= j <= b.len() ==>
            #[trigger] prev[j] == lcs(a@, b@, (i - 1) as nat, j as nat),
    ensures
        cur.len() == b.len() + 1,
        forall|j: int| 0 <= j <= b.len() ==> #[trigger] cur[j] == lcs(a@, b@, i as nat, j as nat),
{
    let mut cur: Vec<u64> = Vec::new();
    cur.push(0);
    for j in 1..b.len() + 1
        invariant
            1 <= i <= a.len(), prev.len() == b.len() + 1, cur.len() == j,
            forall|k: int| 0 <= k <= b.len() ==>
                #[trigger] prev[k] == lcs(a@, b@, (i - 1) as nat, k as nat),
            forall|k: int| 0 <= k < j ==> #[trigger] cur[k] == lcs(a@, b@, i as nat, k as nat),
    {
        if a[i - 1] == b[j - 1] {
            // WHY: without the bound, prev[j - 1] + 1 might overflow as far as Verus knows.
            proof { lemma_lcs_le(a@, b@, (i - 1) as nat, (j - 1) as nat); }
            cur.push(prev[j - 1] + 1);
        } else {
            let p = prev[j];
            let q = cur[j - 1];
            cur.push(if p >= q { p } else { q });
        }
    }
    cur
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Row 0 is all zeros. Row i, column j needs only prev[j - 1], prev[j] (row i - 1) and cur[j - 1]
    (the entry just pushed): exactly the three recursive calls in lcs. W1 is the same row step for
    stairs, which has two calls instead of three; R1 is its bound lemma.
H2. lemma_lcs_le: R1 with three recursive calls, one per smaller pair, whenever i > 0 && j > 0.
    next_row: cur = [0], then for j in 1..b.len() + 1 with prev's facts restated (R3) and the
    "cur so far is row i" invariant (R2); on a match, R4's proof-block call before the + 1.
    lcs_len: row 0 by a push loop (R2), then R5's rolling loop over next_row; answer prev[b.len()].
H3. next_row invariant: 1 <= i <= a.len(), prev.len() == b.len() + 1, cur.len() == j, prev's forall
    from `requires`, forall|k: int| 0 <= k < j ==> #[trigger] cur[k] == lcs(a@, b@, i as nat, k as nat).
    Match case: proof { lemma_lcs_le(a@, b@, (i - 1) as nat, (j - 1) as nat); }
    lcs_len outer invariant: forall|k: int| 0 <= k <= b.len() ==>
        #[trigger] prev[k] == lcs(a@, b@, (i - 1) as nat, k as nat).
*/
