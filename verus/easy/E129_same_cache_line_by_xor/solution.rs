// E129 | Same cache line by XOR | 1-2 min | 64-byte cache lines, line_of spec fn, ^ (XOR) as a high-bits compare, by (bit_vector) on an equality of bools, spec fn inside bit_vector
// GOAL
//   Caches move memory in 64-byte lines: the byte at address a (a u64) lies in line
//   line_of(a) = a / 64, rounded down. Return r == true exactly when a and b lie in the same
//   line. Compute r as a cache's address comparator does, (a ^ b) < 64: ^ is bitwise XOR, so
//   a ^ b has a 1 in each bit where a and b differ, and it is below 64 exactly when they differ
//   only in the 6 offset bits (bits 5..0). / and % (and checked_div, checked_rem and their
//   _euclid forms) are banned: with them the spec's own formula verifies with no proof at all.
// BANNED: /, %, checked_div, checked_rem, checked_div_euclid, checked_rem_euclid
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · same_line
  1. The comparator: XOR the two addresses and compare with the line size, (a ^ b) < 64.      R1
  2. Outside `by (bit_vector)` the verifier knows nothing about ^. One bit_vector assert
     whose fact is an equality of two bools: the comparator's result == the postcondition's
     right-hand side. line_of may appear inside it: the solver unfolds it, / included (R2).
     State the fact about a and b themselves; if you name the result with a `let` first,
     the assert's `requires` must say what that name is (R3).                                R2 R3
  3. Return the comparator's result.
  Checkpoints. Without the step 2 assert: "postcondition not satisfied" on the ensures clause.
  With `let r = (a ^ b) < 64;` and an assert about r that has no `requires`: "bitvector
  assertion not satisfied". With <= 64 in place of < 64: "bitvector assertion not satisfied"
  (a = 0, b = 64 are in different lines, but a ^ b == 64).
*/
// BEGIN SPEC
spec fn line_of(a: u64) -> nat { a as nat / 64 }  // the 64-byte line holding byte a

fn same_line(a: u64, b: u64) -> (r: bool)
    ensures
        r == (line_of(a) == line_of(b)),
// END SPEC
{
    // WHY: the ordinary solver knows nothing about ^; the bit-vector solver proves the link.
    assert(((a ^ b) < 64) == (line_of(a) == line_of(b))) by (bit_vector);
    (a ^ b) < 64
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Return (a ^ b) < 64. The ordinary solver does not know what ^ computes (R1), so the
    postcondition needs one fact from the bit-vector solver.
H2. Assert, by (bit_vector), that the comparator's result equals line_of(a) == line_of(b): an
    equality between two bools, with line_of unfolded by the solver (R2). Write it about a and b
    directly, so it needs no `requires` (R3).
H3. assert(((a ^ b) < 64) == (line_of(a) == line_of(b))) by (bit_vector);
    (a ^ b) < 64
*/
