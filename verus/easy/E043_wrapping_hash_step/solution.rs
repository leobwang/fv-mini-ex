// E043 | Wrapping hash step | 1-3 min | wrapping_mul, wrapping_add
// GOAL
//   One step of a 32-bit multiplicative hash, h * 31 + c modulo 2^32, without overflow errors.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · hash_step
  1. Multiply h by 31 with a wrapping multiplication: no overflow goal, and the result is
     known to be (h * 31) % 0x1_0000_0000.                                                     R1
  2. Widen the byte c to u32 (exact), so that it can be combined with a u32.                   R2
  3. Add the widened c to the product with a wrapping addition: the result is
     (product + c) % 0x1_0000_0000, which is the postcondition.                                R3
  Checkpoints. Plain `h * 31 + c as u32`: "possible arithmetic underflow/overflow" on `h * 31`
  and on the sum. Wrapping multiplication but a plain `+`: the same error on the sum. Without
  step 3 (returning the wrapped product): "postcondition not satisfied". Without step 2
  (passing c unwidened): a Rust type error, "mismatched types: expected `u32`, found `u8`".
*/
// BEGIN SPEC
fn hash_step(h: u32, c: u8) -> (r: u32)
    ensures r == ((h as int * 31) % 0x1_0000_0000 + c as int) % 0x1_0000_0000,
// END SPEC
{
    h.wrapping_mul(31).wrapping_add(c as u32)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. For large h, an exec h * 31 fails its overflow check (R1's first probe), and the spec asks
    for the wrapped value anyway. Which methods wrap instead of failing?
H2. Two wrapping operations, one after the other: a multiplication (R1), then an addition (R3).
    The addition takes a u32, so widen the byte first (R2).
H3. Method calls chain: x.wrapping_mul(k).wrapping_add(y) has the value
    ((x * k) % 0x1_0000_0000 + y) % 0x1_0000_0000 for x, y: u32, the spec's exact shape
    (y = c widened by R2).
*/
