// M231 | Grid-stride loop visits its residue class | 15-20 min | while loop with a u64 counter, loop isolation, exact-description invariant, assert forall, Seq::contains witness, vstd mul lemmas (distributive, commutative, strict_inequality_converse), vstd div_mod lemmas (fundamental, converse)
// GOAL
//   Model: the 1D grid-stride loop of NVIDIA's "CUDA Pro Tip: Write Flexible Kernels with
//   Grid-Stride Loops", for (i = g; i < n; i += stride). Here g is the thread's global index
//   (blockIdx.x * blockDim.x + threadIdx.x, M229's gid) and stride = blockDim.x * gridDim.x is
//   the number of threads in the grid, so 0 <= g < stride. Indices are u32, and no bound on n is
//   given. Return out, the indices thread g visits, in order, and prove: (1) each is below n and
//   leaves remainder g when divided by stride (i % stride == g: g's residue class); (2) out is
//   strictly increasing; (3) every i < n with i % stride == g is in out. (2) and (3) together say
//   that thread g visits each index of its class exactly once. Every i < n has exactly one
//   residue i % stride < stride, so (1)-(3) for every g give the grid-stride guarantee: each
//   index below n is visited by exactly one thread.
//   Banned: nonlinear_arith and the `nonlinear` attribute. Use vstd lemmas for the product and
//   division facts the solver does not find by itself.
// BANNED: nonlinear_arith, nonlinear
//
// GUIDE
//   Entries R1–R10 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};
use vstd::arithmetic::mul::{
    lemma_mul_is_distributive_add_other_way, lemma_mul_is_commutative,
    lemma_mul_strict_inequality_converse,
};

verus! {

/* SKELETON · grid_stride_indices
  The plan: describe out exactly. The k-th index visited is k * stride + g, and the next one is
  out.len() * stride + g. The solver does not derive bounds from these products by itself, so
  keep the bounds that (1) and (2) need as separate, linear invariants, and derive (1) and (3)
  after the loop.
  1. Step i in a u64, from g while i < n: push i as u32, then add stride. (In a u32 the last
     step can pass u32::MAX.) The measure must stay >= 0 when i steps past n.                     R1
  2. Invariants:
       stride > 0                          restated: for the measure and for "below i"          R2
       i == out.len() * stride + g         where the next index comes from
       out[k] == k * stride + g            for every k < out.len(): the exact description
       out[k] < n and out[k] < i           for every k < out.len(): linear bounds
       out[j] < out[k] for j < k           (2) itself
  3. Before the loop out.len() is 0, but the solver does not get out.len() * stride == 0.       R3
  4. In the body, out.len() went up by one and i by stride: split the new product.              R4
  5. After the loop, (1): one lemma call per k turns out[k] == k * stride + g into a remainder,
     inside an assert forall.                                                                 R5 R6
  6. (3): for j < n with j % stride == g, the index of j in out is q = j / stride.
     a. The division identity gives j as a product plus g, with the divisor first.             R7
     b. q < out.len(): j < n <= i, so q * stride < out.len() * stride; cancel stride.            R9
        The cancel call's requires must hold in its own factor order (q * stride): turn the
        product from (a) first, or assert those requires above the call.                       R8
     c. Assert out[q] == j: that names the witness for contains (W2).                           R10
  Checkpoints. Without the restated stride > 0: "decreases not satisfied at end of loop" and
  "invariant not satisfied at end of loop body" on the bounds invariant. Without step 3:
  "invariant not satisfied before loop" on i == out.len() * stride + g. Without step 4:
  "invariant not satisfied at end of loop body" on the same invariant. Without step 5's call:
  "assertion failed" on the assert forall of (1). Without the turn (and no assert in its place):
  "precondition not satisfied" on the cancel call. Without the cancel call: "assertion failed" on
  step 6c's assert and on the assert forall of (3). Without step 6c: "assertion failed" on that
  assert forall only. Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies
  it as it stands.
*/
// BEGIN SPEC
// MODELS: NVIDIA blog "CUDA Pro Tip: Write Flexible Kernels with Grid-Stride Loops": for (int i = blockIdx.x * blockDim.x + threadIdx.x; i < n; i += blockDim.x * gridDim.x)
fn grid_stride_indices(g: u32, stride: u32, n: u32) -> (out: Vec<u32>)
    requires
        0 < stride,
        g < stride,
    ensures
        forall|k: int| 0 <= k < out.len() ==> out[k] < n && out[k] % stride == g,
        forall|j: int, k: int| 0 <= j < k < out.len() ==> out[j] < out[k],
        forall|i: u32| i < n && i % stride == g ==> out@.contains(i),
// END SPEC
{
    let mut out: Vec<u32> = Vec::new();
    let mut i: u64 = g as u64;
    // WHY: out.len() == 0 is known, but out.len() * stride is an opaque product until 0 * stride is.
    assert(0 * stride == 0);
    // WHY: i is a u64. In a u32, `i + stride` overflows when n is near u32::MAX.
    while i < n as u64
        invariant
            0 < stride,
            i == out.len() * stride + g,
            forall|k: int| 0 <= k < out.len() ==> out[k] == k * stride + g,
            forall|k: int| 0 <= k < out.len() ==> out[k] < n && out[k] < i,
            forall|j: int, k: int| 0 <= j < k < out.len() ==> out[j] < out[k],
        decreases n + stride - i,
    {
        out.push(i as u32);
        proof {
            lemma_mul_is_distributive_add_other_way(stride as int, out.len() - 1, 1);
        }
        i = i + stride as u64;
    }
    assert forall|k: int| 0 <= k < out.len() implies out[k] % stride == g by {
        lemma_fundamental_div_mod_converse(out[k] as int, stride as int, k, g as int);
    }
    assert forall|j: u32| j < n && j % stride == g implies out@.contains(j) by {
        let q = j as int / stride as int;
        lemma_fundamental_div_mod(j as int, stride as int);
        lemma_mul_is_commutative(stride as int, q);
        lemma_mul_strict_inequality_converse(q, out.len() as int, stride as int);
        assert(out[q] == j);
    }
    out
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Describe out exactly: out[k] == k * stride + g, with the counter i == out.len() * stride + g
    stepped in a u64 (R1). The loop is W1's counting loop with a Vec; (3) is W2 with an offset g.
H2. Invariants: stride > 0 (R2); i == out.len() * stride + g; out[k] == k * stride + g;
    out[k] < n && out[k] < i; strictly increasing. Before the loop assert the zero product (R3);
    in the body split (out.len() - 1 + 1) * stride after the push (R4). After the loop:
    (1) the converse lemma at (out[k], stride, k, g) per k (R5, R6); (3) the identity at
    (j, stride), the turn, the cancel at (q, out.len(), stride), then out[q] == j (R7–R10).
H3. let mut out: Vec<u32> = Vec::new(); let mut i: u64 = g as u64; assert(0 * stride == 0);
    while i < n as u64
        invariant 0 < stride, i == out.len() * stride + g,
            forall|k: int| 0 <= k < out.len() ==> out[k] == k * stride + g,
            forall|k: int| 0 <= k < out.len() ==> out[k] < n && out[k] < i,
            forall|j: int, k: int| 0 <= j < k < out.len() ==> out[j] < out[k],
        decreases n + stride - i,
    { out.push(i as u32);
      proof { lemma_mul_is_distributive_add_other_way(stride as int, out.len() - 1, 1); }
      i = i + stride as u64; }
    assert forall|k: int| 0 <= k < out.len() implies out[k] % stride == g by {
        lemma_fundamental_div_mod_converse(out[k] as int, stride as int, k, g as int); }
    assert forall|j: u32| j < n && j % stride == g implies out@.contains(j) by {
        let q = j as int / stride as int;
        lemma_fundamental_div_mod(j as int, stride as int);
        lemma_mul_is_commutative(stride as int, q);
        lemma_mul_strict_inequality_converse(q, out.len() as int, stride as int);
        assert(out[q] == j); }
    out
*/
