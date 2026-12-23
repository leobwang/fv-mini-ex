// M248 | Fill against one price level, time priority | 20 min | while with a guarded index, prefix and append invariants, sum-after-push lemma, ghost head, restated fact, min [R59]
// GOAL
//   One price level of an order book: resting holds the open sizes of the orders resting at that
//   price, in time priority (resting[0] arrived first). Sizes are whole shares, each > 0. An
//   incoming order for q shares trades against the level in time priority: it takes the earliest
//   order first and moves on only once that order is fully filled. fill_level(resting, q)
//   returns (fills, rest). With k = fills.len(), the orders touched are resting[0..k):
//     fills[i] = shares taken from resting[i]; every fill is > 0, all but the last are full
//                (fills[i] == resting[i]), and the last is at most its order's size;
//     rest     = the level afterwards (level_after): the last touched order's remainder if it
//                was filled only partly, then the untouched orders resting[k..] in order.
//   sum(s) = s[0] + ... + s[s.len() - 1] (0 for no entries). The total filled is
//   min(q, sum(resting)), and nothing is lost: sum(fills) + sum(rest) == sum(resting). Every
//   order here has the same price, so no fill is worse for the aggressor than an order left resting.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1, W2: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · fill_level
  1. Full fills. Let n = resting.len() and keep left: u64 = q, the shares still wanted. Loop
     with while over i as long as i < n and the order resting[i] fits in left:
     (resting[i] as u64) <= left. Read resting[i] only behind `i < n &&`.                  R1
     Invariants: n == resting.len() and i <= n; fills is the prefix resting[0..i) (R2); the sum
     of that prefix plus left is q (R3). Body: unfold that sum one order (R3), push resting[i],
     subtract it from left (safe by the loop condition), i += 1.                    R1 R2 R3 R4
  2. At most one partial fill. After the loop, i == n or resting[i] > left. If i < n and
     left > 0: push left as u32 to fills and resting[i] - left to rest (both exact, R4), then
     i += 1. Each push changes a sum: unfold the prefix sum one order (R3), and before each
     push call a helper lemma lemma_sum_push(s, x), sum(s.push(x)) == sum(s) + x, with the
     Vec's view before the push (R5). helpers go below the function, outside BEGIN/END SPEC.
                                                                                     R3 R4 R5
  3. Copy the untouched orders: k = i, a ghost head = rest@ (R6), then for j in k..n push
     resting[j]. Invariants:
       n == resting.len()                               a fact from before the loop      R7
       rest@ is head followed by resting[k..j)          the shape of rest so far          R6
       sum(fills@) + sum(rest@) == sum of resting[0..j) nothing lost so far            R3 R5
       sum(fills@) == min(q, sum of resting[0..j))      the min clause, resting cut at j
       by the end of step 2 q is used up whenever orders remain (k < n), restated        R7
     Body: unfold the prefix sum (R3), call the lemma (R5), push.
  4. After the loop, resting@.subrange(0, n) is resting@ (R3); return (fills, rest).
  Checkpoints. With the restated fact of step 3 deleted: "invariant not satisfied at end of
  loop body" on the min invariant (no tree for an invariant). With the lemma call in the loop of
  step 3 deleted: "invariant not satisfied at end of loop body" on the nothing-lost invariant.
  With a bare assert(rest@.push(..).drop_last() =~= rest@) in place of the lemma call before
  the push to the empty rest in step 2: "invariant not satisfied before loop" on the
  nothing-lost invariant. With step 4 deleted: "postcondition not satisfied" on the min clause
  and on the last clause, ✘ sum(r.0.view()) == min(old(q), sum(old(resting).view())) and
  ✘ sum(r.0.view()) + sum(r.1.view()) == sum(old(resting).view()).
*/
// BEGIN SPEC
spec fn sum(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

spec fn min(a: int, b: int) -> int {
    if a <= b { a } else { b }
}

spec fn level_after(resting: Seq<u32>, fills: Seq<u32>) -> Seq<u32> {
    let k = fills.len() as int;
    if k > 0 && fills[k - 1] < resting[k - 1] {
        seq![(resting[k - 1] - fills[k - 1]) as u32] + resting.subrange(k, resting.len() as int)
    } else {
        resting.subrange(k, resting.len() as int)
    }
}

fn fill_level(resting: &Vec<u32>, q: u64) -> (r: (Vec<u32>, Vec<u32>))
    requires
        forall|i: int| 0 <= i < resting.len() ==> resting[i] > 0,
    ensures
        r.0.len() <= resting.len(),
        forall|i: int| 0 <= i < r.0.len() ==> r.0[i] > 0,
        forall|i: int| 0 <= i < r.0.len() - 1 ==> r.0[i] == resting[i],
        r.0.len() > 0 ==> r.0@.last() <= resting[r.0.len() - 1],
        sum(r.0@) == min(q as int, sum(resting@)),
        r.1@ == level_after(resting@, r.0@),
        sum(r.0@) + sum(r.1@) == sum(resting@),
// END SPEC
{
    let n = resting.len();
    let mut fills: Vec<u32> = Vec::new();
    let mut left: u64 = q;
    let mut i: usize = 0;
    // WHY: `i < n &&` first, so resting[i] is read only in bounds.
    while i < n && (resting[i] as u64) <= left
        invariant
            n == resting.len(),
            i <= n,
            fills@ == resting@.subrange(0, i as int),
            sum(resting@.subrange(0, i as int)) + left == q,
        decreases n - i,
    {
        assert(resting@.subrange(0, i + 1).drop_last() =~= resting@.subrange(0, i as int));
        fills.push(resting[i]);
        left = left - resting[i] as u64;
        i = i + 1;
    }
    let mut rest: Vec<u32> = Vec::new();
    if i < n && left > 0 {
        // WHY: left < resting[i] <= u32::MAX here, so `left as u32` is exactly left.
        assert(resting@.subrange(0, i + 1).drop_last() =~= resting@.subrange(0, i as int));
        proof { lemma_sum_push(fills@, left as u32); }
        fills.push(left as u32);
        // WHY: with the lemma the verifier unfolds sum of the empty rest once. A bare drop_last
        // assert would need two unfoldings in a row (sum of the one-entry rest, then sum of the
        // empty sequence), more than its default of one.
        proof { lemma_sum_push(rest@, (resting[i as int] - left) as u32); }
        rest.push(resting[i] - left as u32);
        i = i + 1;
    }
    let k = i;
    let ghost head = rest@;
    for j in k..n
        invariant
            n == resting.len(),
            // WHY: known after step 2, but hidden inside the loop; the min invariant needs it.
            k < n ==> sum(fills@) == q,
            sum(fills@) == min(q as int, sum(resting@.subrange(0, j as int))),
            sum(fills@) + sum(rest@) == sum(resting@.subrange(0, j as int)),
            rest@ == head + resting@.subrange(k as int, j as int),
    {
        assert(resting@.subrange(0, j + 1).drop_last() =~= resting@.subrange(0, j as int));
        proof { lemma_sum_push(rest@, resting[j as int]); }
        rest.push(resting[j]);
    }
    assert(resting@.subrange(0, n as int) =~= resting@);
    (fills, rest)
}

proof fn lemma_sum_push(s: Seq<u32>, x: u32)
    ensures
        sum(s.push(x)) == sum(s) + x,
{
    assert(s.push(x).drop_last() =~= s);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three phases: whole orders while they fit (W1), at most one partial order, then a copy of the
    untouched orders that keeps a running "nothing lost" total (W2). The sums move only when you
    unfold them: R3 on a prefix of resting, the R5 lemma at every push.
H2. Phase 1 invariants: fills@ == resting@.subrange(0, i as int) and
    sum(resting@.subrange(0, i as int)) + left == q (W1's shape). Phase 3 has W2's running total,
    rest@ == head + resting@.subrange(k as int, j as int) (R6), the min clause with resting@ cut
    at j, and one restated fact (R7): by the end of phase 2, q is used up whenever orders remain
    to copy (k < n). Phase 2 may have been skipped (phase 1 used up q exactly), so do not tie
    k < n to a partial fill.
H3. Phase 3:
        for j in k..n
            invariant
                n == resting.len(),
                k < n ==> sum(fills@) == q,
                sum(fills@) == min(q as int, sum(resting@.subrange(0, j as int))),
                sum(fills@) + sum(rest@) == sum(resting@.subrange(0, j as int)),
                rest@ == head + resting@.subrange(k as int, j as int),
        {
            assert(resting@.subrange(0, j + 1).drop_last() =~= resting@.subrange(0, j as int));
            proof { lemma_sum_push(rest@, resting[j as int]); }
            rest.push(resting[j]);
        }
    The lemma's body is one line: assert(s.push(x).drop_last() =~= s);
*/
