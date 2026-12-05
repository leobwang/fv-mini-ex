// M234 | Split-K partials add up to the full dot | 15-20 min | recursive proof fn (induction, decreases), range-split lemma, generalizing the induction count in a helper, min clamping, vstd lemmas (distributive, fundamental_div_mod)
// GOAL
//   Model: split-K GEMM (CUTLASS serial/parallel split-K) for one output element, over int. The
//   element is the dot product of a row a and a column b of length K = a.len():
//   dot(a, b, lo, hi) = a[lo] * b[lo] + ... + a[hi - 1] * b[hi - 1], and 0 when lo >= hi. The K
//   range is cut into `splits` >= 1 slices of chunk = cdiv(K, splits) = (K + splits - 1) / splits
//   elements (K / splits rounded up). The chunk is counted in elements: CUTLASS rounds it up to
//   whole K-tiles of depth kK, so this is the case kK = 1. Slice s runs from
//   k_start(s, K, splits) = min(s * chunk, K) to k_start(s + 1, K, splits), so the last
//   non-empty slice may be short and trailing slices may be empty (K = 9, splits = 4: chunk 3,
//   slices [0,3) [3,6) [6,9) [9,9)). Split s computes partial(a, b, s, splits), the dot over its
//   slice; total(a, b, j, splits) = partial 0 + ... + partial j-1 is the reduction (over int the
//   order of the adds does not matter). Prove
//   (1) lemma_dot_split: a dot range splits at any mid point; (2) lemma_slice_len: a slice never
//   ends before it starts and holds at most chunk elements; (3) split_k: the partials of all
//   `splits` slices add up to the full dot(a, b, 0, K).
//
// GUIDE
//   Entries R1–R3 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod};
use vstd::arithmetic::mul::{lemma_mul_is_distributive_add_other_way};

verus! {

// BEGIN SPEC
// MODELS: cuda-samples matrixMul.cu: Csub += As[ty][k] * Bs[k][tx];
pub open spec fn dot(a: Seq<int>, b: Seq<int>, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if lo >= hi { 0 } else { a[lo] * b[lo] + dot(a, b, lo + 1, hi) }
}

// MODELS: cutlass/gemm/kernel/gemm.h: int gemm_k_iterations = (total_gemm_k_iterations + grid_tiled_shape.k() - 1) / grid_tiled_shape.k();
pub open spec fn cdiv(n: int, bd: int) -> int {
    (n + bd - 1) / bd
}

// MODELS: cutlass/gemm/kernel/gemm.h: int problem_size_k = min(params.problem_size.k(), (threadblock_tile_offset.k() + 1) * params.gemm_k_size);
pub open spec fn k_start(s: int, k: int, splits: int) -> int {
    if s * cdiv(k, splits) < k { s * cdiv(k, splits) } else { k }
}

// MODELS: cutlass/gemm/kernel/gemm.h: mma(gemm_k_iterations, accumulators, iterator_A, iterator_B, accumulators);
pub open spec fn partial(a: Seq<int>, b: Seq<int>, s: int, splits: int) -> int {
    dot(a, b, k_start(s, a.len() as int, splits), k_start(s + 1, a.len() as int, splits))
}

// MODELS: triton/ops/matmul.py (SPLIT_K > 1): tl.atomic_add(C, acc, mask=mask)
pub open spec fn total(a: Seq<int>, b: Seq<int>, j: int, splits: int) -> int
    decreases j,
{
    if j <= 0 { 0 } else { total(a, b, j - 1, splits) + partial(a, b, j - 1, splits) }
}
// END SPEC

/* SKELETON · lemma_dot_split
  dot peels off its FIRST element: when lo < hi, dot(a, b, lo, hi) unfolds by itself to
  a[lo] * b[lo] + dot(a, b, lo + 1, hi). That is one step, never a whole range, so the
  equation for every mid needs induction.
  1. Make the lemma recursive (R1): a `decreases` line between END SPEC and the body (a
     measure that shrinks at each call and stays >= 0), and a case split on whether the left
     part [lo, mid) is empty.                                                                R1
  2. In the non-empty case, call the lemma itself with the first element peeled off. Choose
     which of lo, mid, hi moves so that its requires still hold at the call.                  R1
  Checkpoints. Without the recursive call: "postcondition not satisfied" on the ensures.
  Without the `decreases` line: "recursive function must have a decreases clause".
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
proof fn lemma_dot_split(a: Seq<int>, b: Seq<int>, lo: int, mid: int, hi: int)
    requires
        lo <= mid <= hi,
    ensures
        dot(a, b, lo, hi) == dot(a, b, lo, mid) + dot(a, b, mid, hi),
// END SPEC
    decreases mid - lo,
{
    if lo < mid {
        lemma_dot_split(a, b, lo + 1, mid, hi);
    }
}

/* SKELETON · lemma_slice_len
  Write c for cdiv(k, splits); 0 <= c is known by itself (its numerator is >= 0). The two starts
  are min(s * c, k) and min((s + 1) * c, k), and the verifier splits those cases by itself.
  What it lacks: to it s * c and (s + 1) * c are two unrelated opaque products.
  1. One vstd lemma relates them: (s + 1) * c == s * c + c. Both ensures follow from that
     fact (W1: the same pattern on two clipped scanlines).                                 R2 W1
  Checkpoints. Empty body: "postcondition not satisfied" on both ensures.
*/
// BEGIN SPEC
proof fn lemma_slice_len(k: int, s: int, splits: int)
    requires
        k >= 0,
        splits >= 1,
        s >= 0,
    ensures
        k_start(s, k, splits) <= k_start(s + 1, k, splits),
        k_start(s + 1, k, splits) - k_start(s, k, splits) <= cdiv(k, splits),
// END SPEC
{
    lemma_mul_is_distributive_add_other_way(cdiv(k, splits), s, 1);
}

// WHY: split_k fixes the count at `splits`; this helper frees it, so the recursion can step j.
proof fn lemma_total_prefix(a: Seq<int>, b: Seq<int>, j: int, splits: int)
    requires
        splits >= 1,
        j >= 0,
    ensures
        total(a, b, j, splits) == dot(a, b, 0, k_start(j, a.len() as int, splits)),
    decreases j,
{
    if j > 0 {
        lemma_total_prefix(a, b, j - 1, splits);
        lemma_slice_len(a.len() as int, j - 1, splits);
        lemma_dot_split(a, b, 0, k_start(j - 1, a.len() as int, splits), k_start(j, a.len() as int, splits));
    }
}

/* SKELETON · split_k
  The goal is about total(a, b, splits, splits): the number of partials added and the split
  count are the same variable, so split_k cannot recurse on it (a call at splits - 1 would also
  change every slice). Free the count in a helper first (W2).
  1. A helper lemma of your own, outside the spec regions, for every j >= 0: the first j
     partials add up to the dot from 0 to the start of slice j. Prove it by recursion on j: W2
       a. the recursive call at j - 1;                                                       R1
       b. the glue step needs k_start(j - 1) <= k_start(j) (lemma_dot_split's lo <= mid <= hi,
          with lo = 0): lemma_slice_len at slice j - 1 gives it;
       c. glue the two dot ranges together with lemma_dot_split.
  2. In split_k: the helper at j = splits. Then the start of slice `splits` must be K, that is
     splits * chunk >= K. chunk is a quotient: the division identity for its numerator and
     divisor, together with remainder < divisor, gives it.                                    R3
  Checkpoints. In the helper: without (a) or without (c), "postcondition not satisfied" on the
  helper's ensures; without (b), "precondition not satisfied" on the lemma_dot_split call (its
  lo <= mid <= hi). In split_k: without the helper call, or without the R3 step, "postcondition
  not satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn split_k(a: Seq<int>, b: Seq<int>, splits: int)
    requires
        a.len() == b.len(),
        splits >= 1,
    ensures
        total(a, b, splits, splits) == dot(a, b, 0, a.len() as int),
// END SPEC
{
    lemma_total_prefix(a, b, splits, splits);
    // WHY: chunk = (K + splits - 1) / splits; the identity gives splits * chunk >= K.
    lemma_fundamental_div_mod(a.len() + splits - 1, splits);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) Induction on the left part [lo, mid): it shrinks by one element per call (R1).
    (2) The only missing fact is one about products: (s + 1) * c versus s * c (R2, W1).
    (3) Generalize the count as in W2: total over the first j slices is the dot from 0 to the
    start of slice j. Then show slice `splits` starts at K (R3).
H2. (1) `decreases mid - lo`; if lo < mid, recurse at lo + 1 with mid and hi unchanged.
    (2) lemma_mul_is_distributive_add_other_way with c = cdiv(k, splits) as its first argument.
    (3) Helper lemma_total_prefix(a, b, j, splits), requires splits >= 1 and j >= 0, recursion on
    j: the call at j - 1, lemma_slice_len at slice j - 1, then lemma_dot_split at 0, the start of
    slice j - 1 and the start of slice j. split_k: the helper at splits, then
    lemma_fundamental_div_mod on K + splits - 1 and splits.
H3. (1) the recursive call, under `if lo < mid`: lemma_dot_split(a, b, lo + 1, mid, hi);
    (2) lemma_mul_is_distributive_add_other_way(cdiv(k, splits), s, 1);
    (3) the helper's statement:
            proof fn lemma_total_prefix(a: Seq<int>, b: Seq<int>, j: int, splits: int)
                requires splits >= 1, j >= 0,
                ensures total(a, b, j, splits) == dot(a, b, 0, k_start(j, a.len() as int, splits)),
                decreases j,
        and its glue step (after the call at j - 1 and lemma_slice_len at j - 1):
            lemma_dot_split(a, b, 0, k_start(j - 1, a.len() as int, splits),
                k_start(j, a.len() as int, splits));
*/
