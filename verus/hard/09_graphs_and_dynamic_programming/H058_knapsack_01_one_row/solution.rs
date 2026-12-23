// H058 | 0/1 knapsack in one array | 45-90 min | recursive spec on prefixes, in-place DP, &mut Vec, Vec::set, descending while loop, split invariant, bound lemma
// GOAL
//   Items 0, ..., n-1 (n = w.len() == v.len()) have weights w[i] and values v[i]; cap is the
//   capacity. knap(w, v, i, c) (spec below) is the 0/1 knapsack recurrence over the first i items
//   and capacity c: knap(.., 0, c) = 0; item i-1 is left out when w[i-1] > c, otherwise the larger
//   of "left out" knap(.., i-1, c) and "taken" knap(.., i-1, c - w[i-1]) + v[i-1]. That it is the
//   best total value of a subset of weight <= c is stated in words only. Return
//   knap(w@, v@, n, cap), keeping ONE Vec<u64> dp of length cap + 1 (one entry per capacity) and
//   updating it in place, item by item. The checker sees only the result, not how many Vecs you
//   keep: the one-row rule is the lesson here, not a checked rule. The caps n, cap <= 1_000_000
//   and v[i] <= 1_000_000_000 keep every value at most 10^15, so u64 never overflows.
//
// GUIDE
//   Entries R1–R5 and W1: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used (it also plans
//   the two milestones, where most of the work is).
//   To try a checkpoint, copy this file, edit the copy and run `tools/check-file <copy>`. Plain
//   `./check verus H058` prints the last lines of the output and only the message and location of
//   each earlier error; to see everything, run `./check -v verus H058` (or tools/check-file on this
//   file's path).

use vstd::prelude::*;

verus! {

/* SKELETON · knapsack
  Most of the work is in the two milestones below knapsack. Do them first.
  A. lemma_knap_le: knap(w, v, i, c) <= i * 1_000_000_000, by induction on i (R1).
     1. If i > 0, call the lemma itself on every smaller pair that one level of knap's definition
        mentions: (i - 1, c) always, (i - 1, c - w[i - 1]) only when item i - 1 fits.          R1
  B. item_pass: dp is row i of the table on entry (dp[k] == knap(w@, v@, i, k) for k <= cap),
     row i + 1 on exit. Entries are rewritten in place with dp.set (R2).
     1. Read wi = w[i] and vi = v[i] before the loop. A cursor c starts at cap + 1.
     2. One descending loop: while c > wi, with decreases c; the body starts with c = c - 1. R3
        Entries below wi are never written: item i does not fit there, so row i + 1 is row i.
        You write nothing for them: at the exit c <= wi, the untouched part covers every k < c,
        and Verus unfolds knap one level there, sees w[i] > k, and gets knap(.., i + 1, k) ==
        knap(.., i, k) by itself.
     3. Invariants. The `requires` are not known inside the loop, so restate what the body uses:
          i < w.len() == v.len() <= 1_000_000              for the lemma call and the reads
            (a chain: i < w.len(), w.len() == v.len(), v.len() <= 1_000_000)
          v's bound forall                                for the lemma call and `+ vi`
          wi == w[i as int], vi == v[i as int]            what the two reads stand for
          c <= cap + 1, dp.len() == cap + 1               the cursor and the length
          done part:      entries c ..= cap are row i + 1: forall|k: int| c <= k <= cap ==> …   R4
          untouched part: entries 0 .. c are still row i:  forall|k: int| 0 <= k < c ==> …     R4
     4. Body: keep = dp[c]; call lemma_knap_le in a proof block at the pair that dp[c - wi]
        stands for; take = dp[c - wi] + vi; write the larger of the two at c (dp.set).    W1 R2
        c - wi <= c, and this pass has not written entry c or any entry below it yet, so
        dp[c - wi] is in the untouched part: still row i. That is why the loop descends
        (ascending would read an entry already rewritten, and take item i twice).
  C. knapsack itself.
     1. dp = vec![0; cap + 1]: row 0, all zeros.                                               R5
     2. for i in 0..w.len() { item_pass(w, v, cap, i, &mut dp); } with invariants: the four
        `requires` restated, dp.len() == cap + 1, and dp is row i (a forall in the shape of
        item_pass's `requires`).                                                               R5
     3. After the loop i is w.len(), so dp is row w.len(): return dp[cap].
  Checkpoints. In lemma_knap_le, without either recursive call: "postcondition not satisfied" on
  `knap(w, v, i, c) <= i * 1_000_000_000`. In item_pass: without the lemma call, "possible
  arithmetic underflow/overflow" on `dp[c - wi] + vi`; without the restated
  `i < w.len() == v.len() <= 1_000_000`, or without v's bound forall, "precondition not satisfied"
  on the lemma call and that overflow; without `wi == w[i as int]`, "invariant not satisfied at end
  of loop body" on the done part (without `vi == v[i as int]`: that and the overflow); without
  `c <= cap + 1`, "precondition not satisfied" on the reads dp[c] and dp[c - wi] (without
  `dp.len() == cap + 1`: those and "postcondition not satisfied" on the length clause of `ensures`);
  without the done part, "postcondition not satisfied" on the entries clause of `ensures`; without
  the untouched part, that, "invariant not satisfied at end of loop body" on the done part, and the
  overflow; without `decreases c`, "loop must have a decreases clause". In knapsack: without a
  restated `requires`, "precondition not satisfied" on the item_pass call (without
  `dp.len() == cap + 1`: that and the read dp[cap]); without the row invariant, that and
  "postcondition not satisfied" on `ensures r == …`. Some failing runs also print "note:
  recommendation not met" on an index such as w[i as int] or dp[k]: a hint that the index is not
  known to be in range there, not an extra error.
*/
// BEGIN SPEC
spec fn max(x: int, y: int) -> int {
    if x >= y { x } else { y }
}

spec fn knap(w: Seq<usize>, v: Seq<u64>, i: int, c: int) -> int
    decreases i,
{
    if i <= 0 {
        0
    } else if w[i - 1] > c {
        knap(w, v, i - 1, c)
    } else {
        max(knap(w, v, i - 1, c), knap(w, v, i - 1, c - w[i - 1]) + v[i - 1])
    }
}

fn knapsack(w: &Vec<usize>, v: &Vec<u64>, cap: usize) -> (r: u64)
    requires
        w.len() == v.len(),
        w.len() <= 1_000_000,
        cap <= 1_000_000,
        forall|j: int| 0 <= j < v.len() ==> v[j] <= 1_000_000_000,
    ensures
        r == knap(w@, v@, w.len() as int, cap as int),
// END SPEC
{
    let mut dp: Vec<u64> = vec![0; cap + 1];
    for i in 0..w.len()
        invariant
            w.len() == v.len(),
            w.len() <= 1_000_000,
            cap <= 1_000_000,
            forall|j: int| 0 <= j < v.len() ==> v[j] <= 1_000_000_000,
            dp.len() == cap + 1,
            forall|k: int| 0 <= k <= cap ==> #[trigger] dp[k] == knap(w@, v@, i as int, k),
    {
        item_pass(w, v, cap, i, &mut dp);
    }
    dp[cap]
}

// MILESTONE (optional: change or delete)
// Needed so that `dp[c - wi] + vi` cannot overflow.
proof fn lemma_knap_le(w: Seq<usize>, v: Seq<u64>, i: int, c: int)
    requires
        w.len() == v.len(),
        0 <= i <= v.len(),
        forall|j: int| 0 <= j < v.len() ==> v[j] <= 1_000_000_000,
    ensures
        knap(w, v, i, c) <= i * 1_000_000_000,
    decreases i,
{
    if i > 0 {
        lemma_knap_le(w, v, i - 1, c);
        if w[i - 1] <= c {
            lemma_knap_le(w, v, i - 1, c - w[i - 1]);
        }
    }
}

// MILESTONE (optional: change or delete)
// One item, in place: dp is row i on entry, row i + 1 on exit.
fn item_pass(w: &Vec<usize>, v: &Vec<u64>, cap: usize, i: usize, dp: &mut Vec<u64>)
    requires
        w.len() == v.len(),
        i < w.len() <= 1_000_000,
        cap <= 1_000_000,
        forall|j: int| 0 <= j < v.len() ==> v[j] <= 1_000_000_000,
        old(dp).len() == cap + 1,
        forall|k: int| 0 <= k <= cap ==> #[trigger] old(dp)[k] == knap(w@, v@, i as int, k),
    ensures
        final(dp).len() == cap + 1,
        forall|k: int| 0 <= k <= cap ==> #[trigger] final(dp)[k] == knap(w@, v@, i + 1, k),
{
    let wi = w[i];
    let vi = v[i];
    let mut c = cap + 1;
    while c > wi
        invariant
            i < w.len() == v.len() <= 1_000_000,
            forall|j: int| 0 <= j < v.len() ==> v[j] <= 1_000_000_000,
            wi == w[i as int],
            vi == v[i as int],
            c <= cap + 1,
            dp.len() == cap + 1,
            forall|k: int| c <= k <= cap ==> #[trigger] dp[k] == knap(w@, v@, i + 1, k),
            // WHY: dp[c - wi] is read below the cursor; this part says it is still row i.
            forall|k: int| 0 <= k < c ==> #[trigger] dp[k] == knap(w@, v@, i as int, k),
        decreases c,
    {
        c = c - 1;
        let keep = dp[c];
        // WHY: without the bound, dp[c - wi] + vi might overflow as far as Verus knows.
        proof { lemma_knap_le(w@, v@, i as int, (c - wi) as int); }
        let take = dp[c - wi] + vi;
        dp.set(c, if keep >= take { keep } else { take });
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Row i + 1 at capacity c needs row i at c and at c - w[i], a smaller capacity. Rewrite dp from
    the top capacity down: everything below the cursor is still row i when it is read. R4's shift
    has the same two-part invariant, and W1 is the whole pass for lane (every weight 1).
H2. lemma_knap_le: R1, a call at (i - 1, c) and, when w[i - 1] <= c, at (i - 1, c - w[i - 1]).
    item_pass: R3's descending loop from cap + 1 down to wi, R4's done/untouched invariant, R2's
    dp.set, and W1's proof-block call before the `+ vi`. knapsack: vec![0; cap + 1], then R5's
    loop calling item_pass with &mut dp; the answer is dp[cap].
H3. item_pass loop invariant:
        i < w.len() == v.len() <= 1_000_000,
        forall|j: int| 0 <= j < v.len() ==> v[j] <= 1_000_000_000,
        wi == w[i as int], vi == v[i as int], c <= cap + 1, dp.len() == cap + 1,
        forall|k: int| c <= k <= cap ==> #[trigger] dp[k] == knap(w@, v@, i + 1, k),
        forall|k: int| 0 <= k < c ==> #[trigger] dp[k] == knap(w@, v@, i as int, k),
    decreases c. Body: c = c - 1; let keep = dp[c];
        proof { lemma_knap_le(w@, v@, i as int, (c - wi) as int); }
        let take = dp[c - wi] + vi; dp.set(c, if keep >= take { keep } else { take });
    knapsack loop invariant: the four `requires`, dp.len() == cap + 1,
        forall|k: int| 0 <= k <= cap ==> #[trigger] dp[k] == knap(w@, v@, i as int, k).
*/
