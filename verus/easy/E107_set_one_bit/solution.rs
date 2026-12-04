// E107 | Set one bit | 2-3 min | bit(x, i) spec, exec shift amount, by (bit_vector) with requires, forall over bit positions
// GOAL
//   bit(x, i) says that bit i of x is 1, where bit 0 is the least significant: (x >> i) & 1 == 1.
//   For i < 64, return r: x with bit i set to 1 (bit(r, i)) and every other bit j < 64 of x
//   unchanged (bit(r, j) == bit(x, j)).
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · set_bit
  1. Compute r: x OR a mask whose only 1 is bit i. The mask is a shift of 1, and the shift
     amount must be below 64; the `requires` gives that.                                       R1
  2. One bit-vector assert whose fact is both postconditions joined with &&: the bit i clause
     and the forall over the other positions j (R3). The bit-vector solver sees the body of
     bit, but nothing outside the assert: pass it, as hypotheses, what r is and that i < 64.  R2 W1
  3. Return r.
  Checkpoints. Without step 2: "postcondition not satisfied" on bit(r, i) and on the forall.
  With step 2 but without the hypothesis i < 64: "bitvector assertion not satisfied".
*/
// BEGIN SPEC
spec fn bit(x: u64, i: u64) -> bool {
    (x >> i) & 1 == 1
}

fn set_bit(x: u64, i: u64) -> (r: u64)
    requires i < 64,
    ensures
        bit(r, i),
        forall|j: u64| j < 64 && j != i ==> bit(r, j) == bit(x, j),
// END SPEC
{
    let r = x | (1u64 << i);
    // WHY: the bit-vector solver sees only its own requires, not the fn's `requires` or the let.
    assert(bit(r, i) && forall|j: u64| j < 64 && j != i ==> bit(r, j) == bit(x, j)) by (bit_vector)
        requires
            r == x | (1u64 << i),
            i < 64,
    ;
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Setting a bit is an OR with a mask that has only that bit (R1). The ordinary solver knows
    nothing about | or >>, so the postconditions need the bit-vector solver (R2).
H2. One `by (bit_vector)` assert can prove both clauses at once, forall included (R3, W1). It
    does not see the function's `requires` or the `let`: restate both in its own `requires` (R2).
H3. let r = x | (1u64 << i);
    assert(bit(r, i) && forall|j: u64| j < 64 && j != i ==> bit(r, j) == bit(x, j)) by (bit_vector)
        requires r == x | (1u64 << i), i < 64;
    r
*/
