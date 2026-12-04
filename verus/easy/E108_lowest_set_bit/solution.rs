// E108 | Lowest set bit | 2-3 min | u64::trailing_zeros on a computed word, by (bit_vector) with requires, forall in bit_vector, #[trigger]
// GOAL
//   bit(x, i) says bit i of the u64 x is 1, with bit 0 the least significant (this topic's bit
//   numbering). An interrupt controller has 64 lines; bit i of the masks pending and enabled says
//   line i is pending, and enabled. Given that some line is both (pending & enabled != 0), return
//   the lowest such line r: r < 64, line r is pending and enabled, and no line j < r is both.
//   In other words, r is the lowest set bit of pending & enabled.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · next_irq
  1. Name the word whose lowest set bit is the answer: m = pending & enabled.
  2. r = m.trailing_zeros(). Its vstd spec gives r < 64 (m != 0) and the facts about the bits
     of m: bit r of m is 1, every bit of m below r is 0. Nothing yet about pending or enabled.  R1
  3. One bit_vector assert, a forall over j: bit j of m is bit j of pending AND bit j of
     enabled. Its `requires` says what m is (R2); its #[trigger] sits on a term that the
     postconditions mention (R3).                                                           R2 R3
  4. Return r.
  Checkpoints. Without step 3: "postcondition not satisfied" on bit(pending, r as u64) and on
  bit(enabled, r as u64), with "not all errors may have been reported" (the forall clause
  fails too). Step 3 without its `requires`: "bitvector assertion not satisfied". Step 3 with
  the trigger on bit(m, j) instead: the same errors as without step 3.
*/
// BEGIN SPEC
spec fn bit(x: u64, i: u64) -> bool {
    (x >> i) & 1 == 1
}

fn next_irq(pending: u64, enabled: u64) -> (r: u32)
    requires
        pending & enabled != 0,
    ensures
        r < 64,
        bit(pending, r as u64),
        bit(enabled, r as u64),
        forall|j: u64| j < r ==> !(#[trigger] bit(pending, j) && bit(enabled, j)),
// END SPEC
{
    let m = pending & enabled;
    let r = m.trailing_zeros();
    // WHY: the vstd spec of trailing_zeros speaks about m only; this carries it to pending and enabled.
    assert(forall|j: u64| bit(m, j) == (#[trigger] bit(pending, j) && bit(enabled, j))) by (bit_vector)
        requires m == pending & enabled;
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. No loop: x.trailing_zeros() finds the lowest set bit of a word (R1). Of which word? Its spec
    then speaks only about that word.
H2. Call it on m = pending & enabled, then carry m's facts back to pending and enabled with one
    bit_vector assert that holds for every bit j (R3), and whose `requires` says what m is (R2).
H3. let m = pending & enabled; let r = m.trailing_zeros();
    assert(forall|j: u64| bit(m, j) == (#[trigger] bit(pending, j) && bit(enabled, j)))
        by (bit_vector) requires m == pending & enabled;
    r
*/
