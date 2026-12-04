// E123 | Constant-time select | 2-3 min | constant-time select, & | ! masks, by (bit_vector) per mask value, BANNED branching
// GOAL
//   mask is all zeros (0) or all ones (u64::MAX). Return r == a when mask is all ones and r == b
//   when it is 0, in straight-line code. In crypto, mask is derived from a secret, and a branch on
//   it runs a different path, which an attacker can time. So branching is banned: if, match,
//   loops, and && / || (they short-circuit). So is usize, needed to index a table [b, a] by the
//   secret: a secret-indexed load leaks through the cache.
// BANNED: if, match, while, loop, for, &&, ||, usize
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · ct_select
  1. Compute r in one expression from a, b, mask and !mask with & and |: keep a's bits where
     mask has 1s (R2) and b's bits where !mask has 1s (R3).
  2. Two bit-vector asserts, one per mask value (R2, W1): "mask == u64::MAX ==> (the expression)
     == a" and "mask == 0 ==> (the expression) == b". State them about the expression itself,
     which r was bound to (R1), so no `requires` is needed.
  3. Return r. The ordinary solver joins the two implications with `requires mask == 0 || …`
     into the postcondition: nothing more to add.
  Checkpoints. Without either assert of step 2: "postcondition not satisfied". One assert that
  claims the expression equals a for every mask: "bitvector assertion not satisfied".
*/
// BEGIN SPEC
fn ct_select(mask: u64, a: u64, b: u64) -> (r: u64)
    requires
        mask == 0 || mask == u64::MAX,
    ensures
        r == if mask == u64::MAX { a } else { b },
// END SPEC
{
    let r = (a & mask) | (b & !mask);
    assert(mask == u64::MAX ==> ((a & mask) | (b & !mask)) == a) by (bit_vector);
    assert(mask == 0 ==> ((a & mask) | (b & !mask)) == b) by (bit_vector);
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The ordinary solver knows nothing about & | ! (R1): the proof is bit-vector asserts, one per
    value mask can take (R2). Since `&&` is banned, they are separate asserts.
H2. r = (a & mask) | (b & !mask): with mask all ones the left half is a and the right half 0
    (R2, R3); with mask 0 the other way round. W1 is the same shape with another formula.
H3. let r = (a & mask) | (b & !mask);
    assert(mask == u64::MAX ==> ((a & mask) | (b & !mask)) == a) by (bit_vector);
    assert(mask == 0 ==> ((a & mask) | (b & !mask)) == b) by (bit_vector);
    r
*/
