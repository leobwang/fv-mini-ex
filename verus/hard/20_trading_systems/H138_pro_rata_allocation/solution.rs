// H138 | Pro-rata fill allocation with FIFO residual | 1.5-2 h | u128 product, nonlinear_arith on / and %, narrowing cast, two-pass loop, Vec::set with a sum-update induction, budget invariant, two-index priority invariant
// GOAL
//   Pro-rata matching splits an incoming fill among the orders resting at one price level in
//   proportion to their sizes. This is a frozen reduction of CME-style pro rata with a FIFO
//   residual: no top-order allocation and no minimum-allocation threshold. The leftover lots are
//   handed out FIFO (in time order), one lot per order, and only to orders whose share was
//   rounded down. (A real FIFO residual step may give one order several leftover lots; one lot
//   per order keeps every order at base_i or base_i + 1.)
//   All sizes are whole lots (contracts).
//     resting[i] = w_i > 0   size of order i; order 0 arrived first; n = resting.len(), 1 <= n <= 64
//     sum(s)                 s[0] + ... + s[s.len() - 1] (0 for no entries); W = sum(resting) > 0
//     f <= W                 the fill, in lots
//     base_i = (f * w_i) / W   order i's pro-rata share f * w_i / W rounded down (base below)
//     frac_i = (f * w_i) % W   what the rounding dropped, times W (frac below); 0 when exact
//   allocate(resting, f) returns out, out[i] = lots given to order i, such that:
//     out has n entries; sum(out) == f (the whole fill is given out); out[i] <= w_i;
//     out[i] is base_i or base_i + 1; out[i] == base_i + 1 only if frac_i != 0; and the
//     residual f - (base_0 + ... + base_(n-1)) goes in time priority: if a later order j got
//     base_j + 1, every earlier order i with frac_i != 0 got base_i + 1 too.
//   Together these pin out exactly: the first f - sum(base) orders with frac != 0 get one extra
//   lot. f * w_i can reach about 2^70, so it needs u128.
//
// GUIDE
//   Entries R1–R6 and a worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn sum(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

spec fn base(w: Seq<u32>, f: int, i: int) -> int {
    (f * w[i]) / sum(w)
}

spec fn frac(w: Seq<u32>, f: int, i: int) -> int {
    (f * w[i]) % sum(w)
}
// END SPEC

/* SKELETON · allocate
  The four milestones below the function are the plan: prove them in order, then allocate.
  helpers go below the function, outside BEGIN/END SPEC.
  1. lemma_share_bound: f <= W gives base <= w, and base < w when frac != 0. One
     nonlinear_arith step per ensures clause: it knows / and % by a variable.             R2
  2. lemma_sum_update: sum after one entry changes, by induction on s.len(). Two cases: i is
     the last index, or recurse on s.drop_last(). Each case needs one =~= step.             R4
  3. total: M037's running total over resting, with one more invariant t >= i (every w > 0),
     so that W >= n > 0 afterwards.
  4. floor_shares (pass 1): for i in 0..n, push base_i. Body: bound the product f * w before
     the u128 multiplication (R1); q = p / W; lemma_share_bound gives q <= w, so `q as u32`
     and `q as u64` are exact (R3). Invariants (inside the loop the requires are not known,
     so restate them; sum(resting[0..i)) is short for sum(resting@.subrange(0, i)), the sum of
     the first i sizes; frac_sum(resting@, f, k) = frac_0 + ... + frac_(k-1), a spec fn given
     below the function, just above floor_shares):
       out.len() == i, out[k] == base_k for k < i       every base pushed so far is right
       sb == sum(out@)                                     the running total of the bases
       sb <= sum(resting[0..i)) <= i * 0xFFFF_FFFF         overflow bounds
       sb * W + frac_sum(resting@, f, i) == f * sum(resting[0..i))   the bookkeeping identity
       frac_sum(resting@, f, i) >= 0
     The identity does not survive a pass by itself: one nonlinear_arith step whose requires
     names the old identity and q == (f * w) / W (R5, R2). Two unfoldings in the body: the
     prefix sums as in M037, and sum(out@) after the push, with R4's push form: assert that
     out@.push(q as u32).drop_last() =~= out@, before out.push.
     After the loop, two nonlinear_arith steps give sb <= f and (f - sb) * W == frac_sum(.., n).
                                                                               R1 R2 R3 R4 R5
  5. allocate (pass 2): W = total, (out, sb) = floor_shares, left = f - sb. Then for i in 0..n:
     recompute fr = (f * w) % W in u128 (R1); if left > 0 && fr != 0, call lemma_sum_update,
     out.set(i, out[i] + 1) and left -= 1. lemma_share_bound before the if shows that
     out[i] + 1 cannot overflow. Invariants: W1's five, with base_k in place of old(v)[k] and
     frac_k != 0 in place of "odd"; the restated requires; and R6's budget
       left > 0 ==> left * W <= frac_sum(.., n) - frac_sum(.., i)
     with its (left - 1) * W step in the if.                                            W1 R6
  6. After the loop, R6's last step gives left == 0. Then out[i] <= w_i for every i: an assert
     forall that calls lemma_share_bound at resting[i].                                    R6
  Checkpoints. With the bound before the u128 product in floor_shares deleted: "possible
  arithmetic underflow/overflow" on the product,
  ✘ clip(u128, f) * clip(u128, w) < 340282366920938463463374607431768211456. With the
  lemma_share_bound call in floor_shares deleted: "invariant not satisfied at end of loop body" on
  out[k] == base_k, and the overflow error on sb + q, ✘ sb + clip(u64, q) < 18446744073709551616.
  With the identity's nonlinear_arith step deleted: "invariant not satisfied at end of loop body"
  on the identity; with the old identity dropped from its requires: "assertion failed" on that
  step. With the push unfolding deleted: "invariant not satisfied at end of loop body" on
  sb == sum(out@). In allocate: with the lemma_share_bound call before the if deleted: "possible
  arithmetic underflow/overflow" on out[i] + 1, ✘ tmp% + 1 < 4294967296. With the lemma_sum_update
  call deleted: "invariant not satisfied at end of loop body" on sum(out@) + left == f. With the
  (left - 1) * W step deleted: the same error on the budget invariant. With step 6's left step
  deleted: "postcondition not satisfied" on sum(out@) == f, ✘ sum(out.view()) == old(f). With the
  assert forall deleted: "postcondition not satisfied" on out[i] <= resting[i],
  ✘ out.view().index(i) <= old(resting).view().index(i).
*/
// BEGIN SPEC
fn allocate(resting: &Vec<u32>, f: u64) -> (out: Vec<u32>)
    requires
        1 <= resting.len() <= 64,
        forall|i: int| 0 <= i < resting.len() ==> resting[i] > 0,
        f <= sum(resting@),
    ensures
        out.len() == resting.len(),
        sum(out@) == f,
        forall|i: int| 0 <= i < out.len() ==> out[i] <= resting[i],
        forall|i: int| 0 <= i < out.len() ==>
            out[i] == base(resting@, f as int, i) || out[i] == base(resting@, f as int, i) + 1,
        forall|i: int| 0 <= i < out.len() && out[i] == base(resting@, f as int, i) + 1
            ==> frac(resting@, f as int, i) != 0,
        forall|i: int, j: int| 0 <= i < j < out.len() && out[j] == base(resting@, f as int, j) + 1
            && frac(resting@, f as int, i) != 0 ==> out[i] == base(resting@, f as int, i) + 1,
// END SPEC
{
    let n = resting.len();
    let ww = total(resting);
    let (mut out, sb) = floor_shares(resting, f, ww);
    let mut left: u64 = f - sb;
    for i in 0..n
        invariant
            n == resting.len(),
            ww == sum(resting@),
            0 < ww,
            f <= ww,
            forall|k: int| 0 <= k < n ==> resting[k] > 0,
            out.len() == n,
            forall|k: int| i <= k < n ==> out[k] == base(resting@, f as int, k),
            forall|k: int| 0 <= k < i ==> out[k] == base(resting@, f as int, k)
                || (out[k] == base(resting@, f as int, k) + 1 && frac(resting@, f as int, k) != 0),
            forall|k: int| 0 <= k < i && left > 0 && frac(resting@, f as int, k) != 0
                ==> out[k] == base(resting@, f as int, k) + 1,
            forall|k: int, j: int| 0 <= k < j < i && out[j] == base(resting@, f as int, j) + 1
                && frac(resting@, f as int, k) != 0 ==> out[k] == base(resting@, f as int, k) + 1,
            sum(out@) + left == f,
            // WHY: guarded by left > 0. Unguarded, left == 0 would need the frac_sum tail to be
            // >= 0, which nothing here says.
            left > 0 ==> left * ww <= frac_sum(resting@, f as int, n as int) - frac_sum(resting@, f as int, i as int),
    {
        let w = resting[i];
        assert((f as int) * (w as int) <= 0xFFFF_FFFF_FFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith);
        let p = (f as u128) * (w as u128);
        let fr = p % (ww as u128);
        proof { lemma_share_bound(f as int, w as int, ww as int); }
        if left > 0 && fr != 0 {
            proof {
                lemma_sum_update(out@, i as int, (out[i as int] + 1) as u32);
                // WHY: the budget drops by W while the tail drops by frac_i < W.
                assert((left - 1) * ww == left * ww - ww) by (nonlinear_arith);
            }
            let x = out[i] + 1;
            out.set(i, x);
            left = left - 1;
        }
    }
    // WHY: at i == n the budget invariant says left > 0 ==> left * W <= 0.
    assert(left > 0 ==> left * ww >= ww) by (nonlinear_arith) requires 0 < ww;
    assert forall|i: int| 0 <= i < out.len() implies out[i] <= resting[i] by {
        lemma_share_bound(f as int, resting[i] as int, ww as int);
    }
    out
}

// MILESTONE (optional: change or delete)
// An order's floor share is at most its size, and below it when the share was rounded down.
proof fn lemma_share_bound(f: int, w: int, ww: int)
    requires
        0 <= f <= ww,
        0 < w,
        0 < ww,
    ensures
        (f * w) / ww <= w,
        (f * w) % ww != 0 ==> (f * w) / ww < w,
{
    assert((f * w) / ww <= w) by (nonlinear_arith) requires 0 <= f <= ww, 0 < w, 0 < ww;
    assert((f * w) % ww != 0 ==> (f * w) / ww < w) by (nonlinear_arith)
        requires 0 <= f <= ww, 0 < w, 0 < ww;
}

// MILESTONE (optional: change or delete)
// Changing one entry changes the sum by the difference.
proof fn lemma_sum_update(s: Seq<u32>, i: int, x: u32)
    requires
        0 <= i < s.len(),
    ensures
        sum(s.update(i, x)) == sum(s) - s[i] + x,
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.update(i, x).drop_last() =~= s.drop_last());
    } else {
        assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));
        lemma_sum_update(s.drop_last(), i, x);
    }
}

// MILESTONE (optional: change or delete)
// W = sum(resting), and W >= n (so W > 0).
fn total(resting: &Vec<u32>) -> (t: u64)
    requires
        resting.len() <= 64,
        forall|i: int| 0 <= i < resting.len() ==> resting[i] > 0,
    ensures
        t == sum(resting@),
        t >= resting.len(),
{
    let mut t: u64 = 0;
    for i in 0..resting.len()
        invariant
            resting.len() <= 64,
            forall|k: int| 0 <= k < resting.len() ==> resting[k] > 0,
            t == sum(resting@.subrange(0, i as int)),
            t <= i * 0xFFFF_FFFF,
            t >= i,
    {
        assert(resting@.subrange(0, i + 1).drop_last() =~= resting@.subrange(0, i as int));
        t = t + resting[i] as u64;
    }
    assert(resting@.subrange(0, resting.len() as int) =~= resting@);
    t
}

// frac_0 + ... + frac_(k-1), peeling the last index. The statements of floor_shares and of the
// budget in allocate use it.
spec fn frac_sum(w: Seq<u32>, f: int, k: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else { frac_sum(w, f, k - 1) + frac(w, f, k - 1) }
}

// MILESTONE (optional: change or delete)
// Pass 1: every order's floor share, their total sb, and what the rounding dropped:
// (f - sb) * W == frac_0 + ... + frac_(n-1).
fn floor_shares(resting: &Vec<u32>, f: u64, ww: u64) -> (r: (Vec<u32>, u64))
    requires
        resting.len() <= 64,
        forall|i: int| 0 <= i < resting.len() ==> resting[i] > 0,
        ww == sum(resting@),
        0 < ww,
        f <= ww,
    ensures
        r.0.len() == resting.len(),
        forall|k: int| 0 <= k < resting.len() ==> r.0[k] == base(resting@, f as int, k),
        r.1 == sum(r.0@),
        r.1 <= f,
        (f - r.1) * ww == frac_sum(resting@, f as int, resting.len() as int),
{
    let n = resting.len();
    let mut out: Vec<u32> = Vec::new();
    let mut sb: u64 = 0;
    for i in 0..n
        invariant
            n == resting.len(),
            n <= 64,
            ww == sum(resting@),
            0 < ww,
            f <= ww,
            forall|k: int| 0 <= k < n ==> resting[k] > 0,
            out.len() == i,
            forall|k: int| 0 <= k < i ==> out[k] == base(resting@, f as int, k),
            sb == sum(out@),
            sb <= sum(resting@.subrange(0, i as int)),
            sum(resting@.subrange(0, i as int)) <= i * 0xFFFF_FFFF,
            sb * ww + frac_sum(resting@, f as int, i as int) == f * sum(resting@.subrange(0, i as int)),
            frac_sum(resting@, f as int, i as int) >= 0,
    {
        assert(resting@.subrange(0, i + 1).drop_last() =~= resting@.subrange(0, i as int));
        let w = resting[i];
        // WHY: two variables multiplied: the overflow check needs the product's bound.
        assert((f as int) * (w as int) <= 0xFFFF_FFFF_FFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith);
        let p = (f as u128) * (w as u128);
        let q = p / (ww as u128);
        proof {
            // WHY: q <= w, so the casts below are exact.
            lemma_share_bound(f as int, w as int, ww as int);
            let s0 = sum(resting@.subrange(0, i as int));
            let fs = frac_sum(resting@, f as int, i as int);
            let fw = f * w;
            // WHY: nonlinear_arith sees only its requires, so the old identity goes there.
            assert((sb + q) * ww + (fs + fw % (ww as int)) == f * (s0 + w)) by (nonlinear_arith)
                requires sb * ww + fs == f * s0, fw == f * w, q == fw / (ww as int), ww > 0;
        }
        // WHY: sum(out@) after the push unfolds to sum(out@.push(q).drop_last()) + q; this names
        // that drop_last as the old out@ (R4, push form).
        assert(out@.push(q as u32).drop_last() =~= out@);
        out.push(q as u32);
        sb = sb + q as u64;
    }
    assert(resting@.subrange(0, n as int) =~= resting@);
    proof {
        let fs = frac_sum(resting@, f as int, n as int);
        assert(sb <= f) by (nonlinear_arith) requires sb * ww + fs == f * ww, fs >= 0, ww > 0;
        assert((f - sb) * ww == fs) by (nonlinear_arith) requires sb * ww + fs == f * ww;
    }
    (out, sb)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two passes. Pass 1 (floor_shares) pushes every base_i and keeps a bookkeeping identity
    between the bases, the fracs and f (R5). Pass 2 (allocate) is W1's loop with base_i as the
    old value and frac_i != 0 as "eligible", plus R6's budget, which shows the residual runs out.
H2. Pass 1's identity: sb * W + frac_sum(resting@, f, i) == f * sum(resting@.subrange(0, i)).
    One pass adds base_i * W + frac_i on the left and f * w_i on the right; nonlinear_arith
    knows f * w_i == W * base_i + frac_i (R2) once its requires names the old identity and q.
    Pass 2's budget: left > 0 ==> left * W <= frac_sum(.., n) - frac_sum(.., i). A +1 lowers
    left * W by W and the tail by frac_i < W.
H3. Pass 2 invariants (besides the restated requires and out.len() == n):
        forall|k: int| i <= k < n ==> out[k] == base(resting@, f as int, k),
        forall|k: int| 0 <= k < i ==> out[k] == base(resting@, f as int, k)
            || (out[k] == base(resting@, f as int, k) + 1 && frac(resting@, f as int, k) != 0),
        forall|k: int| 0 <= k < i && left > 0 && frac(resting@, f as int, k) != 0
            ==> out[k] == base(resting@, f as int, k) + 1,
        forall|k: int, j: int| 0 <= k < j < i && out[j] == base(resting@, f as int, j) + 1
            && frac(resting@, f as int, k) != 0 ==> out[k] == base(resting@, f as int, k) + 1,
        sum(out@) + left == f,
        left > 0 ==> left * ww <= frac_sum(resting@, f as int, n as int) - frac_sum(resting@, f as int, i as int),
    In the if: lemma_sum_update(out@, i as int, (out[i as int] + 1) as u32) and
    assert((left - 1) * ww == left * ww - ww) by (nonlinear_arith). After the loop:
    assert(left > 0 ==> left * ww >= ww) by (nonlinear_arith) requires 0 < ww;
    Pass 1's step: assert((sb + q) * ww + (fs + fw % (ww as int)) == f * (s0 + w)) by
    (nonlinear_arith) requires sb * ww + fs == f * s0, fw == f * w, q == fw / (ww as int), ww > 0;
    Pass 1's push (R4): assert(out@.push(q as u32).drop_last() =~= out@); just before out.push,
    next to M037's assert(resting@.subrange(0, i + 1).drop_last() =~= resting@.subrange(0, i as int));
*/
