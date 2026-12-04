// M119 | Longest palindromic subsequence (interval DP) | 10-15 min | interval DP, rows by window length, rolling rows, nested loops, bound in a row invariant
// GOAL
//   a is a byte string of length n <= 10_000. A subsequence of a keeps some of its bytes in their
//   order; a palindrome reads the same backwards. lps_spec(a, i, len) is the length of the
//   longest palindromic subsequence of the window a[i], …, a[i+len-1], by the interval
//   recurrence: 0 for an empty window (len = 0) and 1 for one byte (len = 1); when the two end
//   bytes a[i] and a[i+len-1] are equal, lps_spec of the inner window (start i+1, length len-2)
//   plus 2; else the larger (larger(x, y) = max(x, y)) of lps_spec of the window without its
//   first byte (start i+1, length len-1) and lps_spec of the window without its last byte
//   (start i, length len-1). Return lps_spec(a@, 0, n), the answer for the whole string, as a u64.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.
//   To try a checkpoint, edit problem.rs in place and restore it.

use vstd::prelude::*;

verus! {

/* SKELETON · lps
  1. n = a.len(); return 0 when n == 0. Row len of the table holds lps_spec(a@, i, len) for every
     window start i, so it has n - len + 1 entries. Make row 0 (n + 1 zeros) and row 1 (n ones)
     with vec!, as prev2 and prev1.                                                           R1
  2. One loop for len in 2..n + 1. Its invariants describe the two rows it keeps, shifted by the
     loop variable: n == a.len(); prev2 is row len - 2 and prev1 is row len - 1 (length and
     entries). Each entry also carries a bound, at most its row's window length, in the same
     forall: forall|x: int| 0 <= x < n - len + 3 ==> #[trigger] prev2[x] == … && prev2[x] <= …   R2 R4 W2
  3. In the body, a new row cur, filled by an inner loop for i in 0..n - len + 1 that pushes the
     entry of window (i, len): prev2[i + 1] + 2 when a[i] == a[i + len - 1], else the larger of
     prev1[i + 1] and prev1[i] (exec max: if p >= q { p } else { q }).                          W1
  4. The inner loop's invariants: the outer ones restated, the outer range 2 <= len <= n
     restated too, then cur.len() == i and every entry pushed so far right and bounded.         R3 W1
  5. After the inner loop rotate: prev2 = prev1; prev1 = cur. After the outer loop prev1 is row
     n, one entry: return prev1[0].                                                        R2 W2
  Checkpoints. Without the bounds (all of them): "possible arithmetic underflow/overflow" on
  prev2[i + 1] + 2. Without the bound on cur's entries only: "invariant not satisfied at end of
  loop body" on the outer prev1 invariant. Without the inner 2 <= len <= n: "precondition not
  satisfied" at a[i] and "possible arithmetic underflow/overflow" on i + len - 1. Without the
  outer prev1 invariant: "postcondition not satisfied" on r == lps_spec(…), and the inner prev1
  invariant is "not satisfied before loop". Without cur.len() == i: "invariant not satisfied at
  end of loop body" on cur's entries invariant, and a second one on the outer prev1.len()
  invariant. Plain ./check prints only the last 25 lines, so it shows the first error and the
  count "2 errors"; run ./check -v verus M119 to see both.
*/
// BEGIN SPEC
spec fn larger(x: int, y: int) -> int {
    if x >= y { x } else { y }
}

spec fn lps_spec(a: Seq<u8>, i: int, len: int) -> int
    decreases len,
{
    if len <= 0 {
        0
    } else if len == 1 {
        1
    } else if a[i] == a[i + len - 1] {
        lps_spec(a, i + 1, len - 2) + 2
    } else {
        larger(lps_spec(a, i + 1, len - 1), lps_spec(a, i, len - 1))
    }
}

fn lps(a: &Vec<u8>) -> (r: u64)
    requires
        a.len() <= 10_000,
    ensures
        r == lps_spec(a@, 0, a.len() as int),
// END SPEC
{
    let n = a.len();
    if n == 0 {
        return 0;
    }
    let mut prev2: Vec<u64> = vec![0; n + 1];
    let mut prev1: Vec<u64> = vec![1; n];
    for len in 2..n + 1
        invariant
            n == a.len(),
            prev2.len() == n - len + 3,
            prev1.len() == n - len + 2,
            forall|x: int| 0 <= x < n - len + 3 ==> #[trigger] prev2[x] == lps_spec(a@, x, len - 2) && prev2[x] <= len - 2,
            forall|x: int| 0 <= x < n - len + 2 ==> #[trigger] prev1[x] == lps_spec(a@, x, len - 1) && prev1[x] <= len - 1,
    {
        let mut cur: Vec<u64> = Vec::new();
        for i in 0..n - len + 1
            invariant
                n == a.len(),
                // WHY: loop isolation hides the outer range too; a[i] and i + len - 1 need len >= 1.
                2 <= len <= n,
                prev2.len() == n - len + 3,
                prev1.len() == n - len + 2,
                cur.len() == i,
                // WHY: the bound is what keeps prev2[i + 1] + 2 from overflowing.
                forall|x: int| 0 <= x < n - len + 3 ==> #[trigger] prev2[x] == lps_spec(a@, x, len - 2) && prev2[x] <= len - 2,
                forall|x: int| 0 <= x < n - len + 2 ==> #[trigger] prev1[x] == lps_spec(a@, x, len - 1) && prev1[x] <= len - 1,
                forall|x: int| 0 <= x < i ==> #[trigger] cur[x] == lps_spec(a@, x, len as int) && cur[x] <= len,
        {
            if a[i] == a[i + len - 1] {
                cur.push(prev2[i + 1] + 2);
            } else {
                let p = prev1[i + 1];
                let q = prev1[i];
                cur.push(if p >= q { p } else { q });
            }
        }
        prev2 = prev1;
        prev1 = cur;
    }
    prev1[0]
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Fill the table by window length, not by prefix: row len needs only rows len - 1 and len - 2,
    so keep those two and rotate them each round (R2). Rows 0 and 1 are constants (R1). Each new
    row is built by push, as in W1, inside the outer loop (W2).
H2. Outer invariants: n == a.len(); prev2.len() == n - len + 3 and prev1.len() == n - len + 2;
    each row's entries equal lps_spec of their window AND are at most the window length (R4),
    or prev2[i + 1] + 2 may overflow. Inner invariants: all of those restated, plus 2 <= len <= n
    (R3: the outer range is forgotten too, and a[i + len - 1] needs it), cur.len() == i, and
    cur's entries so far right and at most len.
H3. outer: invariant n == a.len(), prev2.len() == n - len + 3, prev1.len() == n - len + 2,
        forall|x: int| 0 <= x < n - len + 3 ==> #[trigger] prev2[x] == lps_spec(a@, x, len - 2) && prev2[x] <= len - 2,
        forall|x: int| 0 <= x < n - len + 2 ==> #[trigger] prev1[x] == lps_spec(a@, x, len - 1) && prev1[x] <= len - 1,
    inner: invariant (all five again), 2 <= len <= n, cur.len() == i,
        forall|x: int| 0 <= x < i ==> #[trigger] cur[x] == lps_spec(a@, x, len as int) && cur[x] <= len,
    body: if a[i] == a[i + len - 1] { cur.push(prev2[i + 1] + 2); }
          else { let p = prev1[i + 1]; let q = prev1[i]; cur.push(if p >= q { p } else { q }); }
*/
