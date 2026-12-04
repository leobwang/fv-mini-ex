// E124 | SFI address masking | 2-3 min | SFI mask, by (bit_vector) with requires, | instead of +, aligned region, ==> in a bit-vector fact
// GOAL
//   Software fault isolation (SFI, as in NaCl): untrusted code may touch only its sandbox, the
//   2^16 addresses base ..= base + 0xFFFF, where base is 64 KiB aligned (base & 0xFFFF == 0: its
//   low 16 bits are 0). Instead of bounds-checking an address a, SFI forces it into the sandbox
//   with a mask. Return r: inside the sandbox, and equal to a whenever a already was inside.
//   Branches and clamps are banned: the point of SFI is a rewrite with no test and no branch.
// BANNED: if, match, while, loop, for, min, max, clamp
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · sandbox_addr
  1. Keep only the offset bits of a: a mask with sixteen 1s, a & 0xFFFF (below 0x10000).      R1
  2. Put the offset into the sandbox with OR, not +: r = base | offset. OR cannot overflow,
     and it never takes r past base + 0xFFFF.                                                  R2
  3. One bit-vector assert whose fact is both postconditions joined with &&; the second is an
     implication (==>). The solver sees only the assert's own requires: pass it what r is and
     that base is aligned. Alignment is what makes an inside address map to itself.          R3 W1
  4. Return r.
  Checkpoints. Without step 3: "postcondition not satisfied" on both postconditions. With
  step 3 but without the alignment hypothesis: "bitvector assertion not satisfied".
*/
// BEGIN SPEC
fn sandbox_addr(base: u64, a: u64) -> (r: u64)
    requires
        base & 0xFFFF == 0,
    ensures
        base <= r < base + 0x10000,
        (base <= a < base + 0x10000) ==> r == a,
// END SPEC
{
    let r = base | (a & 0xFFFF);
    // WHY: the bit-vector solver sees neither the `let` nor the function's `requires`.
    assert(base <= r < base + 0x10000 && (base <= a < base + 0x10000 ==> r == a)) by (bit_vector)
        requires
            r == base | (a & 0xFFFF),
            base & 0xFFFF == 0,
    ;
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Masking keeps the low 16 bits of a (R1), and OR-ing them into base cannot overflow or leave
    the sandbox (R2). The ordinary solver knows nothing about & and |: the postconditions need
    the bit-vector solver.
H2. One `by (bit_vector)` assert can prove both postconditions at once, joined with && (W1).
    The second holds only because base's low 16 bits are 0: restate that, and what r is, in the
    assert's own `requires` (R3).
H3. let r = base | (a & 0xFFFF);
    assert(base <= r < base + 0x10000 && (base <= a < base + 0x10000 ==> r == a)) by (bit_vector)
        requires r == base | (a & 0xFFFF), base & 0xFFFF == 0;
    r
*/
