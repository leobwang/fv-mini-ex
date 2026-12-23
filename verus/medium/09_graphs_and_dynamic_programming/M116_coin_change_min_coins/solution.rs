// M116 | Minimum number of coins | 15-20 min | 1D DP table, INF sentinel, Option-valued spec, nested loops, mutually recursive spec
// GOAL
//   coins holds n = coins.len() coin values coins[0], …, coins[n-1], each usable any number of
//   times (a value 0 is never used). mc(coins@, c) is the fewest coins whose values add up to
//   exactly c: Some(m), or None when no choice of coins does. The frozen recursion below is taken
//   as the definition of that fewest: it is the usual DP recurrence "1 + the fewest for c - coin,
//   minimized over the last coin used" (that it is the true optimum is not proved here). It goes
//   through mcj(coins, c, j), that minimum taken over the first j values only: for c >= 1, the
//   fewest coins for c when the last coin used is one of coins[0], …, coins[j-1] and the others
//   may be any coin. So mcj(coins, c, j) is Some(0) for c == 0 and None when j == 0; else it is
//   `fewer` (the smaller Some; None loses) of mcj(coins, c, j-1) (last coin among the first j-1
//   values) and, when 1 <= coins[j-1] <= c, `one_more` of mc(coins, c - coins[j-1]) (last coin
//   coins[j-1]; None stays None, Some(m) becomes Some(m + 1)). mc(coins, c) is mcj(coins, c, n).
//   Return the answer as a u64, with INF = u64::MAX for "impossible": decode(r) reads r back as
//   an Option<nat>, and the postcondition is decode(r) == mc(coins@, amount). amount <= 1_000_000.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.
//   To try a checkpoint, copy this file, edit the copy and run `tools/check-file <copy>`.

use vstd::prelude::*;

verus! {

/* SKELETON · min_coins
  1. The table dp: Vec<u64>, where dp[x] stands for mc(coins@, x). Push 0 (mc of 0 is Some(0)),
     then one loop for i in 1..amount + 1 whose body computes best for amount i and pushes it.
     Invariants: amount <= 1_000_000, restated (loop isolation); dp.len() == i; and every entry
     so far is right AND bounded (the sentinel, or at most its own amount x):
       forall|x: int| 0 <= x < i ==> decode(#[trigger] dp[x]) == mc(coins@, x) && …         R1 R3
  2. In the body: best: u64 starts at u64::MAX (mcj(coins@, i, 0) is None); an inner loop
     for k in 0..coins.len() folds in coins[k]; after it, push best.                          R1
  3. The inner loop's invariants: what its body needs from the outer loop, restated (the cap
     as i <= 1_000_000, dp.len() == i, the table invariant), and best stands for
     mcj(coins@, i as int, k as int) (the fewest for i whose last coin is one of
     coins[0], …, coins[k-1]) and is bounded by i the same way.                             R4 R3
  4. Inner body: coin = coins[k]; if 1 <= coin <= i, read prev = dp[i - coin]; test
     prev != u64::MAX before prev + 1, and keep prev + 1 if it is below best.                  R2
  5. After the loops the table invariant at x = amount is the postcondition: return dp[amount].
  Checkpoints. Without the u64::MAX test of step 4: "possible arithmetic underflow/overflow" on
  prev + 1. Without the inner loop's restated table invariant: "invariant not satisfied at end
  of loop body" on best's invariant; without its dp.len() == i: "precondition not satisfied" at
  dp[i - coin]. Without the bound on best: "invariant not satisfied at end of loop body" on the
  outer table invariant. Without the bound on the table entries (in both loops), or without the
  inner i <= 1_000_000: the same on best's invariant. Without the outer restated cap:
  "invariant not satisfied before loop" on the inner i <= 1_000_000.
*/
// BEGIN SPEC
spec fn decode(r: u64) -> Option<nat> {
    if r == u64::MAX { None } else { Some(r as nat) }
}

spec fn fewer(a: Option<nat>, b: Option<nat>) -> Option<nat> {
    match (a, b) {
        (Some(x), Some(y)) => if x <= y { a } else { b },
        (Some(_), None) => a,
        (None, _) => b,
    }
}

spec fn one_more(o: Option<nat>) -> Option<nat> {
    match o {
        Some(m) => Some(m + 1),
        None => None,
    }
}

spec fn mc(coins: Seq<usize>, c: int) -> Option<nat>
    decreases c, coins.len() + 1,
{
    mcj(coins, c, coins.len() as int)
}

spec fn mcj(coins: Seq<usize>, c: int, j: int) -> Option<nat>
    decreases c, j,
{
    if c == 0 {
        Some(0)
    } else if c < 0 || j <= 0 {
        None
    } else if 1 <= coins[j - 1] <= c {
        fewer(mcj(coins, c, j - 1), one_more(mc(coins, c - coins[j - 1])))
    } else {
        mcj(coins, c, j - 1)
    }
}

fn min_coins(coins: &Vec<usize>, amount: usize) -> (r: u64)
    requires
        amount <= 1_000_000,
    ensures
        decode(r) == mc(coins@, amount as int),
// END SPEC
{
    let mut dp: Vec<u64> = Vec::new();
    dp.push(0);
    for i in 1..amount + 1
        invariant
            amount <= 1_000_000,
            dp.len() == i,
            forall|x: int| 0 <= x < i ==> decode(#[trigger] dp[x]) == mc(coins@, x) && (dp[x] == u64::MAX || dp[x] <= x),
    {
        let mut best: u64 = u64::MAX;
        for k in 0..coins.len()
            invariant
                i <= 1_000_000,
                dp.len() == i,
                forall|x: int| 0 <= x < i ==> decode(#[trigger] dp[x]) == mc(coins@, x) && (dp[x] == u64::MAX || dp[x] <= x),
                // WHY: the bounds (with the cap) keep prev + 1 below u64::MAX, so a real count
                // never lands on the sentinel and decodes as None.
                decode(best) == mcj(coins@, i as int, k as int) && (best == u64::MAX || best <= i),
        {
            let coin = coins[k];
            if 1 <= coin && coin <= i {
                let prev = dp[i - coin];
                // WHY: prev may be the sentinel; INF + 1 overflows (and would mean "impossible + 1").
                if prev != u64::MAX && prev + 1 < best {
                    best = prev + 1;
                }
            }
        }
        dp.push(best);
    }
    dp[amount]
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Bottom-up: dp[x] for every amount x = 0..amount, one u64 cell each with u64::MAX for None
    (R1). Each new entry is the smallest dp[i - coin] + 1 over the coins, found by an inner loop
    (R4) that works like W1's d: never add 1 to the sentinel (R2), and keep a bound (R3).
H2. Outer invariants: the cap, restated; dp.len() == i; every entry decodes to mc(coins@, x) and
    is u64::MAX or <= x (R1, R3). Inner invariants: the same three, restated for the inner loop
    (R4, with the cap as i <= 1_000_000), and best decodes to mcj(coins@, i as int, k as int) and
    is u64::MAX or <= i. mcj recurses on its index j (here the loop's k), so it unfolds by
    itself: no assert needed.
H3. outer: invariant amount <= 1_000_000, dp.len() == i,
        forall|x: int| 0 <= x < i ==> decode(#[trigger] dp[x]) == mc(coins@, x) && (dp[x] == u64::MAX || dp[x] <= x),
    inner: invariant i <= 1_000_000, dp.len() == i, (the same forall),
        decode(best) == mcj(coins@, i as int, k as int) && (best == u64::MAX || best <= i),
    body: if 1 <= coin && coin <= i { let prev = dp[i - coin];
              if prev != u64::MAX && prev + 1 < best { best = prev + 1; } }
*/
