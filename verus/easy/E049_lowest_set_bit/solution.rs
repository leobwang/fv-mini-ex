// E049 | Lowest set bit | 1-2 min | u64::trailing_zeros, vstd std_specs::bits
// GOAL
//   bit(x, k) = (x >> k) & 1 is bit k of x (bit 0 is the least significant), so it is 0 or 1.
//   For a nonzero x: u64, return r, the position of its lowest 1 bit: r < 64, bit r of x is 1,
//   and every bit below r is 0. Rust's bit-counting methods on integers carry vstd specs; one of
//   them says exactly this, minimality included, so no loop is needed.
//
// GUIDE
//   Entry R1 (the one new construct) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lowest_bit
  1. Return the result of the std method that counts the 0 bits below the lowest 1 bit.       R1
     Its vstd spec gives all three postconditions; x != 0 is what rules out r == 64.
  Checkpoints. Without the step (the stub's 0): "postcondition not satisfied" on
  bit(x, r) == 1; the other two clauses hold for r == 0.
*/
// BEGIN SPEC
spec fn bit(x: u64, k: u32) -> u64 {
    (x >> k) & 1
}

fn lowest_bit(x: u64) -> (r: u32)
    requires x != 0,
    ensures
        r < 64,
        bit(x, r) == 1,
        forall|k: u32| k < r ==> #[trigger] bit(x, k) == 0,
// END SPEC
{
    x.trailing_zeros()
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not write a loop. Look at what Verus already knows about the integer methods that count
    bits (R1).
H2. The method you want counts the 0 bits below the lowest 1 bit. Its vstd spec (always on) says:
    the result is at most 64, it is 64 only for x == 0, bit r is 1 when r < 64, and every bit
    below r is 0. Entry R1 uses the same method on another type.
H3. The whole body: x.trailing_zeros()
*/
