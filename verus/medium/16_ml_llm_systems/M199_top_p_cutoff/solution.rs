// M199 | Nucleus (top-p) cutoff | 15-20 min | cross-multiplied fraction threshold, minimality invariant, nonlinear bound in a loop guard, two-pass loop
// GOAL
//   Nucleus (top-p) sampling (Holtzman et al.; the top_p parameter of vLLM's sampler) keeps the
//   smallest set of most likely next tokens whose probability mass reaches p, and samples only
//   from them. The candidates arrive sorted by weight, largest first (the output order of top-k):
//   w[i] is the integer weight of candidate i, total = sum(w@) > 0 is the sum of all weights, and
//   candidate i has probability w[i] / total. The threshold is a fraction p = num / den with
//   0 < num <= den. No floats: "the first k candidates hold mass at least p" is the
//   cross-multiplied den * sum(w[..k]) >= num * total, where sum(w[..k]) = w[0] + ... + w[k-1],
//   written sum(w@.subrange(0, k)).
//   top_p returns the cutoff k: 1 <= k <= w.len(), the first k candidates reach p, and the first
//   k - 1 do not. So k is the smallest such count, and the two inequalities pin it down.
//   Model: one decoding step's candidate list, one thread. Bounds: at most 2^16 candidates, each
//   weight and den at most 2^16, so every sum fits in u64 (sum <= 2^32, den * sum <= 2^48). The
//   descending order gives the cutoff its meaning; the proof never uses it.
//
// GUIDE
//   Entries R1–R4 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · top_p
  1. Pass 1, the total: M037's running total. total: u64 (start 0), for i in 0..w.len(), with
     invariants: the restated bounds w.len() <= 65536 and w[j] <= 65536 (loop isolation), total
     is the sum of w@.subrange(0, i as int), and total <= i * 65536 (so `total + w[i]` cannot
     overflow). Body: the drop_last =~= unfold step, then add w[i] widened to u64. After the
     loop: assert(w@.subrange(0, w.len() as int) =~= w@), so total == sum(w@).
  2. The threshold need = num * total in u64. Before computing it, one nonlinear assert on the
     chain 0 < num * total <= LITERAL (2^48). Its `requires`: the bounds and positivity of num
     and total. The literal bounds the product (the overflow); the 0 < part is what later rules
     out k == 0 (the empty prefix has mass 0 < need).                                    R1, R2
  3. Existence: the whole list reaches p. One nonlinear assert den * total >= num * total; its
     `requires` hold num <= den and total >= 0. Without it, a scan that stops at
     k == w.len() has no proof that the full list qualifies.                                 R2
  4. Pass 2, the scan: acc: u64 and k: usize (start 0), one while loop whose guard is two
     conjuncts: a candidate is left AND den * acc (in u64) is still below need. Their order is
     free here (the guard reads no element, and R3 bounds the product); bounds first is just
     E128's habit. decreases w.len() - k.                                                 R3, W1
  5. Invariants of pass 2:
       k <= w.len() <= 65536, and w[j] <= 65536, den <= 65536     restated (loop isolation)
       acc is the sum of the first k weights, with its linear bound                         W1
       den * acc <= LITERAL                       the guard's product cannot overflow       R3
       the previous prefix had NOT reached p: true at k = 0, and for k >= 1 a strict
         inequality on the first k - 1 weights (work out the formula)                       R4
  6. Body: unfold sum one weight (=~=), add w[k] widened, k = k + 1, then re-prove the R3
     bound with one nonlinear assert whose `requires` are den's bound and acc's bound
     (acc <= 2^32, from k <= 65536).                                                        R3
  7. Return k. The negated guard, the invariants and steps 2 and 3 give the three ensures.
  Checkpoints. Without the step-1 =~= after the loop: "postcondition not satisfied" on the
  second ensures, and "requires not satisfied" on the step-2 assert (0 < total is not known).
  Without the step-2 assert: "possible arithmetic underflow/overflow" on num as u64 * total
  (✘ clip(u64, num) * total < 18446744073709551616) and "postcondition not satisfied" on
  1 <= k <= w.len(). Without the step-3 assert: "postcondition not satisfied" on the second
  ensures. Without the R3 invariant: "possible arithmetic underflow/overflow" on the guard's
  product. Without the step-6 assert: "invariant not satisfied at end of loop body" on the R3
  invariant. Without the restated den <= 65536: "requires not satisfied" on the step-6 assert.
  Without the R4 invariant: "postcondition not satisfied" on the third ensures.
*/
// BEGIN SPEC
spec fn sum(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

fn top_p(w: &Vec<u32>, num: u32, den: u32) -> (k: usize)
    requires
        1 <= w.len() <= 65536,
        forall|i: int| 0 <= i < w.len() ==> w[i] <= 65536,
        forall|i: int, j: int| 0 <= i <= j < w.len() ==> w[i] >= w[j],
        sum(w@) > 0,
        0 < num <= den <= 65536,
    ensures
        1 <= k <= w.len(),
        den * sum(w@.subrange(0, k as int)) >= num * sum(w@),
        den * sum(w@.subrange(0, k - 1)) < num * sum(w@),
// END SPEC
{
    let mut total: u64 = 0;
    for i in 0..w.len()
        invariant
            w.len() <= 65536,
            forall|j: int| 0 <= j < w.len() ==> w[j] <= 65536,
            total == sum(w@.subrange(0, i as int)),
            total <= i * 65536,
    {
        assert(w@.subrange(0, i + 1).drop_last() =~= w@.subrange(0, i as int));
        total = total + w[i] as u64;
    }
    assert(w@.subrange(0, w.len() as int) =~= w@);
    // WHY: the literal bounds the exec product; 0 < need is what rules out k == 0 at the end.
    assert(0 < num * total <= 0x1_0000_0000_0000) by (nonlinear_arith)
        requires 0 < num <= 65536, 0 < total <= 0x1_0000_0000;
    // WHY: num <= den, so the full list reaches p: the scan cannot run off the end unsatisfied.
    assert(den * total >= num * total) by (nonlinear_arith)
        requires num <= den, total >= 0;
    let need = num as u64 * total;
    let mut acc: u64 = 0;
    let mut k: usize = 0;
    while k < w.len() && (den as u64) * acc < need
        invariant
            k <= w.len() <= 65536,
            forall|j: int| 0 <= j < w.len() ==> w[j] <= 65536,
            den <= 65536,
            acc == sum(w@.subrange(0, k as int)),
            acc <= k * 65536,
            // WHY: the guard's product is checked before any body line runs, so its bound is an invariant.
            den * acc <= 0x1_0000_0000_0000,
            k == 0 || den * sum(w@.subrange(0, k - 1)) < need,
        decreases w.len() - k,
    {
        assert(w@.subrange(0, k + 1).drop_last() =~= w@.subrange(0, k as int));
        acc = acc + w[k] as u64;
        k = k + 1;
        assert(den * acc <= 0x1_0000_0000_0000) by (nonlinear_arith)
            requires den <= 65536, acc <= 0x1_0000_0000;
    }
    k
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two loops: M037's running total, then a scan shaped like W1 whose stop test is the
    cross-multiplied threshold (R1). Every fact about den * …, num * … is nonlinear: bound each
    exec product by a literal (R1, R3), and get positivity and num <= den scaling from R2.
H2. Before the scan: 0 < num * total <= 2^48 (R1 + R2: overflow, and k >= 1 later) and
    den * total >= num * total (R2: the full list qualifies, so the scan stops in time). Scan:
    W1's loop with need in place of q, plus the minimality invariant of R4 for the third
    ensures.
H3. Before the scan:
      assert(0 < num * total <= 0x1_0000_0000_0000) by (nonlinear_arith)
          requires 0 < num <= 65536, 0 < total <= 0x1_0000_0000;
      assert(den * total >= num * total) by (nonlinear_arith) requires num <= den, total >= 0;
    scan invariant (besides W1's):  k == 0 || den * sum(w@.subrange(0, k - 1)) < need,
    body, after k = k + 1:
      assert(den * acc <= 0x1_0000_0000_0000) by (nonlinear_arith)
          requires den <= 65536, acc <= 0x1_0000_0000;
*/
