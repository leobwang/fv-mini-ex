// M117 | Maximum subarray sum (Kadane) | 15-20 min | Kadane DP, optimum spec, ghost witness indices, assert forall, while loop, overflow bound [R24]
// GOAL
//   Kadane's algorithm, in one pass. A slice a[x..k) of a (0 <= x <= k <= a.len()) is
//   a@.subrange(x, k); sum(s) is the sum of a Seq<i32> as an int, and the empty slice (x == k)
//   sums to 0. Return r, the largest sum of any slice: some slice sums to exactly r, and no slice
//   sums to more. The empty slice counts, so r >= 0 (an all-negative a gives 0).
//   a.len() <= 0x7FFF_FFFF (2^31 - 1) keeps every slice sum, and so r, inside i64.
//
// GUIDE
//   Entries R1–R3, W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · max_subarray
  1. Two running values cur and best (i64, both start 0) and three ghost witness indices
     (let ghost mut …: int = 0): c, where cur's slice starts; lo and hi, best's slice.         R1
  2. One pass: let mut i: usize = 0; while i < a.len() … decreases a.len() - i. A while loop,
     not for: the trigger of cur's forall invariant mentions i (cheatsheet Traps).             W2
  3. Invariants. cur is the best sum of a slice that ENDS at i; best is the best sum of any
     slice inside a[0..i):
       0 <= i <= a.len() <= 0x7FFF_FFFF            range, and the `requires` restated          R2
       0 <= cur <= i * 0x7FFF_FFFF                 both ends, so cur + a[i] cannot overflow    R2
       cur is the sum of a[c..i)                   0 <= c <= i && cur == sum(…)                R1
       no slice a[x..i) sums to more than cur      forall|x: int| 0 <= x <= i ==> …            W2
       best is the sum of a[lo..hi)                0 <= lo <= hi <= i && best == sum(…)        R1
       no slice a[x..k) with k <= i beats best     forall|x: int, k: int| 0 <= x <= k <= i …   W1
  4. In the body: unfold sum on every slice that ends at i + 1, all starts at once (R3). Then
     cur + a[i] (a[i] widened to i64); when it is not positive, reset cur to 0 and c to i + 1.
     If cur > best, copy cur into best and set lo, hi to cur's slice. Then i = i + 1.       R3 R1
  5. After the loop return best: the invariants at i == a.len() are the postconditions.
  Checkpoints. Without the whole R3 assert forall block (step 4): "invariant not satisfied at
  end of loop body" on cur's sum invariant and on cur's forall invariant. Without the reset of
  c: the same on cur's sum invariant. Without setting lo, hi: the same on best's sum invariant.
  Without the restated `requires`, or without either end of cur's bound: "possible arithmetic
  underflow/overflow" on cur + a[i]. Without cur's forall invariant: "invariant not satisfied at
  end of loop body" on best's forall invariant. Without best's sum invariant: "postcondition not
  satisfied" on the exists clause.
*/
// BEGIN SPEC
spec fn sum(s: Seq<i32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

fn max_subarray(a: &Vec<i32>) -> (r: i64)
    requires
        a.len() <= 0x7FFF_FFFF,
    ensures
        exists|x: int, k: int| 0 <= x <= k <= a.len() && sum(#[trigger] a@.subrange(x, k)) == r,
        forall|x: int, k: int| 0 <= x <= k <= a.len() ==> sum(#[trigger] a@.subrange(x, k)) <= r,
// END SPEC
{
    let mut cur: i64 = 0;
    let mut best: i64 = 0;
    let ghost mut c: int = 0;
    let ghost mut lo: int = 0;
    let ghost mut hi: int = 0;
    let mut i: usize = 0;
    // WHY: a while loop, not `for`: the trigger of cur's forall invariant mentions i, and in a
    // `for` loop such an invariant fails at the loop exit and at the end of the body.
    while i < a.len()
        invariant
            0 <= i <= a.len() <= 0x7FFF_FFFF,
            0 <= cur <= i * 0x7FFF_FFFF,
            0 <= c <= i && cur == sum(a@.subrange(c, i as int)),
            forall|x: int| 0 <= x <= i ==> sum(#[trigger] a@.subrange(x, i as int)) <= cur,
            0 <= lo <= hi <= i && best == sum(a@.subrange(lo, hi)),
            forall|x: int, k: int| 0 <= x <= k <= i ==> sum(#[trigger] a@.subrange(x, k)) <= best,
        decreases a.len() - i,
    {
        // WHY: sum peels the last element, so a[x..i+1) unfolds to a[x..i) + a[i] only after
        // this =~=, and cur's forall invariant needs it at every start x.
        assert forall|x: int| 0 <= x <= i implies
            #[trigger] sum(a@.subrange(x, i + 1)) == sum(a@.subrange(x, i as int)) + a[i as int] by {
            assert(a@.subrange(x, i + 1).drop_last() =~= a@.subrange(x, i as int));
        }
        let t = cur + a[i] as i64;
        if t > 0 {
            cur = t;
        } else {
            cur = 0;
            proof { c = i + 1; }
        }
        if cur > best {
            best = cur;
            proof { lo = c; hi = i + 1; }
        }
        i = i + 1;
    }
    best
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Kadane keeps two values: cur, the best sum of a slice ending at the current index (the empty
    slice counts, so cur >= 0), and best, the best so far. Per element: cur = max(0, cur + a[i]),
    best = max(best, cur). Ghost indices record where each one's slice lies (R1).
H2. cur's invariants are W2's (every slice ending at i is <= cur) plus "cur is the sum of
    a[c..i)"; best's are W1's (a witness slice, and nothing seen beats it). Each pass unfolds
    sum at every start with one assert forall (R3). Bound cur on both sides (R2) and restate the
    `requires`. Use a while loop (W2).
H3. let mut cur: i64 = 0; let mut best: i64 = 0;
    let ghost mut c: int = 0; let ghost mut lo: int = 0; let ghost mut hi: int = 0;
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a.len() <= 0x7FFF_FFFF,
            0 <= cur <= i * 0x7FFF_FFFF,
            0 <= c <= i && cur == sum(a@.subrange(c, i as int)),
            forall|x: int| 0 <= x <= i ==> sum(#[trigger] a@.subrange(x, i as int)) <= cur,
            0 <= lo <= hi <= i && best == sum(a@.subrange(lo, hi)),
            forall|x: int, k: int| 0 <= x <= k <= i ==> sum(#[trigger] a@.subrange(x, k)) <= best,
        decreases a.len() - i,
    {
        assert forall|x: int| 0 <= x <= i implies
            #[trigger] sum(a@.subrange(x, i + 1)) == sum(a@.subrange(x, i as int)) + a[i as int] by {
            assert(a@.subrange(x, i + 1).drop_last() =~= a@.subrange(x, i as int));
        }
        let t = cur + a[i] as i64;
        if t > 0 { cur = t; } else { cur = 0; proof { c = i + 1; } }
        if cur > best { best = cur; proof { lo = c; hi = i + 1; } }
        i = i + 1;
    }
    best
*/
