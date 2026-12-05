// M236 | Odd strides are conflict-free | 15-20 min | GPU shared-memory banks, vstd div_mod lemma (mul_mod_noop_right), by (bit_vector) with requires, int to u32 bridge, assert forall, refuting a forall with a witness
// GOAL
//   Model: CUDA C++ Programming Guide, shared memory for compute capability 5.x and later,
//   reduced to one rule: 32 banks of 4-byte words, and word address w lies in bank(w) = w % 32
//   (no 64-bit bank mode, no multi-phase requests). A warp is 32 lanes. In one request lane l
//   (0 <= l < 32) reads word(base, l, s) = base + l * s: start word base >= 0, stride s >= 0 words,
//   as when the lanes read one column of a row-major tile whose rows are s words long.
//   conflict_free(base, s): any two lanes that hit the same bank read the same word (a broadcast).
//   A matrix-transpose kernel stages a 32x32 tile in shared memory and the warp then reads one
//   column of it, so the stride is the row length: 32 unpadded, 33 with one pad column.
//   Prove lemma_odd: every odd stride is conflict-free (why that kernel pads its tile to 33
//   columns). Prove lemma_even: no even stride s > 0 is conflict-free (32 is not).
//   Banned: nonlinear_arith and the `nonlinear` attribute. One such call proves the five-bit fact
//   behind lemma_odd; the exercise asks the bit-vector solver for it instead.
// BANNED: nonlinear_arith, nonlinear
//
// GUIDE
//   Entries R1–R5 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_mul_mod_noop_right};

verus! {

// BEGIN SPEC
// MODELS: CUDA C++ Programming Guide, Compute Capability 5.x, Shared Memory: 32 banks; successive 32-bit words map to successive banks.
pub open spec fn bank(w: int) -> int {
    w % 32
}

// MODELS: NVIDIA blog 'An Efficient Matrix Transpose in CUDA C/C++': __shared__ float tile[TILE_DIM][TILE_DIM+1]; ... = tile[threadIdx.x][threadIdx.y + j];
pub open spec fn word(base: int, l: int, s: int) -> int {
    base + l * s
}

// MODELS: CUDA C++ Programming Guide, Compute Capability 5.x, Shared Memory: a bank conflict needs two threads accessing different words in the same bank; the same word is a broadcast.
pub open spec fn conflict_free(base: int, s: int) -> bool {
    forall|l1: int, l2: int|
        #![trigger bank(word(base, l1, s)), bank(word(base, l2, s))]
        0 <= l1 < 32 && 0 <= l2 < 32 && bank(word(base, l1, s)) == bank(word(base, l2, s))
            ==> word(base, l1, s) == word(base, l2, s)
}
// END SPEC

/* SKELETON · lemma_odd
  Why it holds: lanes l1 and l2 hit the same bank exactly when (l1 - l2) * s is a multiple of 32.
  An odd s has no factor 2, so 32 would have to divide l1 - l2, which lies strictly between -32
  and 32: only l1 == l2 is left. The verifier cannot run that argument for an unbounded s, but
  the fact depends only on five-bit numbers, and those the bit-vector solver checks exhaustively.
  1. conflict_free(base, s) is a forall. Prove it for arbitrary lanes l1, l2 that satisfy its
     premise, with an `assert forall … implies … by { … }` (same trigger group as
     conflict_free, or Verus prints a trigger note). Steps 2-4 go inside the block.           R4
  2. bank and word unfold by themselves, and base adds the same amount on both sides (% by a
     literal is automatic). What is left is l * s, a product with an unbounded factor.
     lemma_mul_mod_noop_right gives x * (y % m) % m == (x * y) % m: it replaces s by s % 32
     inside the product. One call per lane.                                                   R1
  3. Now only l1, l2 and s % 32 matter, each in [0, 32): name them as u32 values.              R3
  4. Ask the bit-vector solver the five-bit fact: equal products mod 32 mean equal lanes. It
     sees only its own requires, so restate there what it needs about the u32 values.     R2 W1
  Checkpoints. Empty body: "postcondition not satisfied" on conflict_free(base, s). Without
  either lemma call, or without the bit_vector assert: "assertion failed" on the assert forall's
  conclusion word(base, l1, s) == word(base, l2, s). A bit_vector assert whose requires lack the
  odd fact or either lane's bound: "bitvector assertion not satisfied". Try a checkpoint on a
  copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
proof fn lemma_odd(base: int, s: int)
    requires
        0 <= base,
        0 <= s,
        s % 2 == 1,
    ensures
        conflict_free(base, s),
// END SPEC
{
    assert forall|l1: int, l2: int|
        #![trigger bank(word(base, l1, s)), bank(word(base, l2, s))]
        0 <= l1 < 32 && 0 <= l2 < 32 && bank(word(base, l1, s)) == bank(word(base, l2, s))
        implies word(base, l1, s) == word(base, l2, s) by {
        lemma_mul_mod_noop_right(l1, s, 32);
        lemma_mul_mod_noop_right(l2, s, 32);
        let r = (s % 32) as u32;
        let x1 = l1 as u32;
        let x2 = l2 as u32;
        // WHY: the bit-vector solver sees only its own requires, not l1 < 32 from the premise.
        assert((x1 * r) % 32 == (x2 * r) % 32 ==> x1 == x2) by (bit_vector)
            requires
                r % 2 == 1,
                x1 < 32,
                x2 < 32,
        ;
    }
}

/* SKELETON · lemma_even
  !conflict_free(base, s) is the negation of a forall: it holds once there is a pair of lanes
  that hit the same bank at different words. The verifier never invents that pair.
  1. Choose the two lanes. Which lane l in (0, 32) makes l * s a multiple of 32 for every even s?
     Once the lanes are literals, all the arithmetic is linear and automatic.
  2. Assert the bank fact at your pair, so that the trigger terms of conflict_free appear there
     (the different words then follow from s > 0).                                             R5
  Checkpoints. Empty body: "postcondition not satisfied" on !conflict_free(base, s). An assert
  that mentions only the two words (word(…) != word(…)) gives the same error: it has no bank term.
*/
// BEGIN SPEC
proof fn lemma_even(base: int, s: int)
    requires
        0 <= base,
        0 < s,
        s % 2 == 0,
    ensures
        !conflict_free(base, s),
// END SPEC
{
    // WHY: 16 * s == 32 * (s / 2); the assert puts the trigger terms at lanes 0 and 16.
    assert(bank(word(base, 0, s)) == bank(word(base, 16, s)));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. lemma_odd: an assert forall over two lanes (R4); inside, reduce the stride mod 32 (R1), then
    let the bit-vector solver check the five-bit fact (R2, R3), as W1 does on 8 channels.
    lemma_even: name a colliding pair of lanes by asserting their bank fact (R5).
H2. lemma_odd: one lemma_mul_mod_noop_right call per lane turns bank(word(base, l, s)) into a
    function of l and s % 32. Cast l1, l2 and s % 32 to u32 and assert, by (bit_vector), that
    (x1 * r) % 32 == (x2 * r) % 32 implies x1 == x2, with requires r odd and both lanes below 32.
    lemma_even: lanes 0 and 16, since 16 * s == 32 * (s / 2) for an even s.
H3. lemma_odd:
      assert forall|l1: int, l2: int|
          #![trigger bank(word(base, l1, s)), bank(word(base, l2, s))]
          0 <= l1 < 32 && 0 <= l2 < 32 && bank(word(base, l1, s)) == bank(word(base, l2, s))
          implies word(base, l1, s) == word(base, l2, s) by {
          lemma_mul_mod_noop_right(l1, s, 32);
          lemma_mul_mod_noop_right(l2, s, 32);
          let r = (s % 32) as u32;
          let x1 = l1 as u32;
          let x2 = l2 as u32;
          assert((x1 * r) % 32 == (x2 * r) % 32 ==> x1 == x2) by (bit_vector)
              requires r % 2 == 1, x1 < 32, x2 < 32;
      }
    lemma_even: assert(bank(word(base, 0, s)) == bank(word(base, 16, s)));
*/
