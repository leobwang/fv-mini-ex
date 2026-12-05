// M229 | Each element owned by exactly one thread | 10-15 min | exists with a witness and #[trigger], vstd mul lemmas (inequality, distributive, commutative), vstd div_mod lemmas (fundamental, converse, div_plus_one, div_is_ordered)
// GOAL
//   Model: a 1D CUDA launch (blockIdx.x and threadIdx.x only), for any block size bd > 0
//   (blockDim.x). Thread t (0 <= t < bd) of block b (b >= 0) handles the global index
//   gid(b, t, bd) = b * bd + t. To cover n >= 0 elements the host launches cdiv(n, bd) blocks,
//   cdiv(n, bd) = (n + bd - 1) / bd, which is n / bd rounded up. Prove the three facts behind
//   "each element is owned by exactly one thread": (1) lemma_gid_bound: every thread of a g-block
//   grid has gid < g * bd; (2) lemma_covered: every i in [0, n) is the gid of some thread of the
//   cdiv(n, bd)-block launch; (3) lemma_unique: two threads with the same gid are the same thread.
//   Banned: nonlinear_arith and the `nonlinear` attribute. One such call, given the requires,
//   proves each lemma; the exercise is to build the same facts from named vstd lemmas.
// BANNED: nonlinear_arith, nonlinear
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W3, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{
    lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_div_plus_one,
    lemma_div_is_ordered,
};
use vstd::arithmetic::mul::{
    lemma_mul_inequality, lemma_mul_is_distributive_add_other_way, lemma_mul_is_commutative,
};

verus! {

// BEGIN SPEC
// MODELS: cuda-samples vectorAdd.cu: int i = blockDim.x * blockIdx.x + threadIdx.x;
pub open spec fn gid(b: int, t: int, bd: int) -> int {
    b * bd + t
}

// MODELS: cuda-samples vectorAdd.cu: int blocksPerGrid = (numElements + threadsPerBlock - 1) / threadsPerBlock;
pub open spec fn cdiv(n: int, bd: int) -> int {
    (n + bd - 1) / bd
}
// END SPEC

/* SKELETON · lemma_gid_bound
  gid unfolds by itself, so the goal is b * bd + t < g * bd. To the verifier a product of two
  unknowns is an opaque number: it cannot compare b * bd with g * bd. Since t < bd, it is enough
  that one block more still fits: (b + 1) * bd <= g * bd.
  1. Multiplying both sides of b + 1 <= g by bd >= 0 keeps <=: a vstd lemma.                  R1
  2. (b + 1) * bd is again one opaque product. Split it into b * bd + 1 * bd with the
     distributive lemma whose sum stands on the left of the product (W1 combines 1 and 2).    R2
  Checkpoints. Empty body, or either call alone: "postcondition not satisfied" on
  gid(b, t, bd) < g * bd. Try a checkpoint on a copy of this file: `tools/check-file <copy>`
  verifies it as it stands.
*/
// BEGIN SPEC
proof fn lemma_gid_bound(b: int, t: int, bd: int, g: int)
    requires
        0 <= b < g,
        0 <= t < bd,
    ensures
        gid(b, t, bd) < g * bd,
// END SPEC
{
    lemma_mul_inequality(b + 1, g, bd);
    lemma_mul_is_distributive_add_other_way(bd, b, 1);
}

/* SKELETON · lemma_covered
  The owner of element i is block i / bd, thread i % bd (0 <= i % bd < bd and 0 <= i / bd are
  known by themselves). Three facts about that pair are missing.
  1. Its gid is i. The division identity for i and bd gives the product as bd * (i / bd);   R4
     gid writes it (i / bd) * bd, so turn it round.                                          R5
  2. The block is launched: i / bd < cdiv(n, bd). Since i < n, bd + i <= n + bd - 1. One
     vstd lemma adds one to the quotient for one more bd (R6), another keeps <= when dividing
     (R7): together, as in W3.                                                            R6 R7
  3. Name the witness: assert that the gid term at (i / bd, i % bd) equals i (W2).            R3
  Checkpoints. Without either call of step 1: "assertion failed" on step 3's assert. Without
  either call of step 2, or without step 3: "postcondition not satisfied" on the exists.
*/
// BEGIN SPEC
proof fn lemma_covered(i: int, n: int, bd: int)
    requires
        bd > 0,
        0 <= i < n,
    ensures
        exists|b: int, t: int| 0 <= b < cdiv(n, bd) && 0 <= t < bd && #[trigger] gid(b, t, bd) == i,
// END SPEC
{
    lemma_fundamental_div_mod(i, bd);
    lemma_mul_is_commutative(bd, i / bd);
    lemma_div_plus_one(i, bd);
    lemma_div_is_ordered(bd + i, n + bd - 1, bd);
    assert(gid(i / bd, i % bd, bd) == i);
}

/* SKELETON · lemma_unique
  Both pairs split the same number x = gid(b1, t1, bd) into a quotient and a remainder in
  [0, bd), and that split is unique.
  1. Name x with a `let`. The converse lemma at (x, bd, b1, t1) gives b1 == x / bd and
     t1 == x % bd.                                                                            R8
  2. The same at (x, bd, b2, t2): its requires x == b2 * bd + t2 is the hypothesis.            R8
  Checkpoints. Without either call: "postcondition not satisfied" on b1 == b2 and on t1 == t2.
*/
// BEGIN SPEC
proof fn lemma_unique(b1: int, t1: int, b2: int, t2: int, bd: int)
    requires
        0 <= b1,
        0 <= b2,
        0 <= t1 < bd,
        0 <= t2 < bd,
        gid(b1, t1, bd) == gid(b2, t2, bd),
    ensures
        b1 == b2,
        t1 == t2,
// END SPEC
{
    let x = gid(b1, t1, bd);
    lemma_fundamental_div_mod_converse(x, bd, b1, t1);
    lemma_fundamental_div_mod_converse(x, bd, b2, t2);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each lemma is one idea. (1) b * bd + t < g * bd because one block more still fits:
    (b + 1) * bd <= g * bd (R1, R2, W1). (2) An exists: the owner of i is block i / bd, thread
    i % bd; prove three facts about it and assert the gid term there (R3, W2). (3) A quotient
    and a remainder in [0, bd) are unique (R8).
H2. (1) lemma_mul_inequality at b + 1 <= g gives (b + 1) * bd <= g * bd (R1); the distributive
    lemma turns (b + 1) * bd into b * bd + bd (R2).
    (2) lemma_fundamental_div_mod(i, bd) and lemma_mul_is_commutative make gid(i / bd, i % bd, bd)
    equal i (R4, R5); i / bd < cdiv(n, bd) is W3 with x = i, y = n + bd - 1 (R6, R7).
    (3) x = gid(b1, t1, bd); one converse call per pair.
H3. (1) lemma_mul_inequality(b + 1, g, bd); lemma_mul_is_distributive_add_other_way(bd, b, 1);
    (2) lemma_fundamental_div_mod(i, bd); lemma_mul_is_commutative(bd, i / bd);
        lemma_div_plus_one(i, bd); lemma_div_is_ordered(bd + i, n + bd - 1, bd);
        assert(gid(i / bd, i % bd, bd) == i);
    (3) let x = gid(b1, t1, bd);
        lemma_fundamental_div_mod_converse(x, bd, b1, t1);
        lemma_fundamental_div_mod_converse(x, bd, b2, t2);
*/
