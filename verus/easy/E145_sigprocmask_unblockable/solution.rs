// E145 | SIGKILL and SIGSTOP cannot be blocked | 2-3 min | Linux sigprocmask SIG_BLOCK, signal n is bit n-1, constant mask, & ! to clear bits, <==> per bit, by (bit_vector) with requires
// GOAL
//   Signals are numbered 1 to 64. A signal mask is a u64 in which signal n is bit n - 1 (bit 0 is
//   the least significant), and bit(b, i) says bit i of b is 1: (b >> i) & 1 == 1. sigprocmask
//   with SIG_BLOCK adds the signals in set (an arbitrary value from user space) to the blocked
//   mask, except that SIGKILL (signal 9, so bit 8) and SIGSTOP (signal 19, so bit 18) can never be
//   blocked: Linux drops them silently. Return r: for every bit i < 64, bit i of r is 1 exactly
//   when it is 1 in blocked or in set, and i is neither 8 nor 18.
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · sig_block
  1. The mask of the two signals that cannot be blocked: one shifted 1 per signal, ORed. Signal n
     is bit n - 1, so the shift amounts are the bit numbers, not the signal numbers.          R1
  2. r is the union of blocked and set, with the mask's bits cleared.                         R2
  3. One bit-vector assert whose fact is the postcondition's forall over bit positions i. It
     sees nothing outside the assert: its `requires` says what r is. The <==> asks for both
     directions at every bit: no bit outside the allowed ones, and every allowed one.        R2 R3 W1
  4. Return r.
  Checkpoints. Without step 3: "postcondition not satisfied" on the forall. With step 3 but
  without its `requires`, or with the mask built from 9 and 19: "bitvector assertion not
  satisfied". With step 3 but r = blocked | set (step 2 without clearing): the same.
*/
// BEGIN SPEC
spec fn bit(b: u64, i: u64) -> bool {
    (b >> i) & 1 == 1
}

fn sig_block(blocked: u64, set: u64) -> (r: u64)
    ensures
        forall|i: u64| i < 64 ==> (#[trigger] bit(r, i) <==> ((bit(blocked, i) || bit(set, i)) && i != 8 && i != 18)),
// END SPEC
{
    let r = (blocked | set) & !((1u64 << 8) | (1u64 << 18));
    // WHY: the bit-vector solver sees only its own requires, not the let that defines r.
    assert(forall|i: u64| i < 64 ==> (bit(r, i) <==> ((bit(blocked, i) || bit(set, i)) && i != 8 && i != 18))) by (bit_vector)
        requires
            r == (blocked | set) & !((1u64 << 8) | (1u64 << 18)),
    ;
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Blocking is a union (|) followed by clearing two bits (& !mask), R2. The ordinary solver knows
    nothing about |, & or >>, so the postcondition needs the bit-vector solver.
H2. The mask is (1u64 << 8) | (1u64 << 18): bit numbers, one less than the signal numbers (R1).
    One `by (bit_vector)` assert proves the whole forall, both directions of the <==> (R3, W1); its
    `requires` restates what r is (R2).
H3. let r = (blocked | set) & !((1u64 << 8) | (1u64 << 18));
    assert(forall|i: u64| i < 64 ==> (bit(r, i) <==> ((bit(blocked, i) || bit(set, i)) && i != 8 && i != 18)))
        by (bit_vector) requires r == (blocked | set) & !((1u64 << 8) | (1u64 << 18));
    r
*/
