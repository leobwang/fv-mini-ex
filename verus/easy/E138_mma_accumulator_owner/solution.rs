// E138 | Who owns accumulator element (r, c) | 2-3 min | mma.m16n8k16 accumulator fragment (PTX), fragment layout as int spec fns, inverting an index map, reading digits back with / and % by a literal, tuple result
// GOAL
//   Model: PTX ISA, warp-level mma.sync with shape m16n8k16; this problem is the layout of the
//   accumulator C/D (16 rows x 8 columns) alone, so element values do not appear. A warp has 32
//   lanes and each lane holds 4 accumulator registers: register i (0 <= i < 4) of lane l
//   (0 <= l < 32) holds tile element (crow(l, i), ccol(l, i)), where
//     crow(l, i) = l / 4 + 8 * (i / 2)     ccol(l, i) = 2 * (l % 4) + i % 2
//   (/ and % are floor division and remainder). Implement owner(r, c): for a row r < 16 and a
//   column c < 8, return the pair (lane, register) that holds element (r, c).
//
// GUIDE
//   Entries R1–R2 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · owner
  1. Read the layout backwards, one digit at a time. Split the row r into two digits base 8,
     r % 8 and r / 8, and the column c into two digits base 2, c / 2 and c % 2. Match each digit
     with one term of crow or ccol: which is the lane's group l / 4, which l % 4, which i / 2,
     which i % 2? Each digit is in range because r < 16 and c < 8.                         R1
  2. Put the lane back together from its two digits (4 * group + position in the group) and
     the register from its two (2 * upper half + parity).                                     R1
  3. Return the pair (lane, register), lane first. No proof lines are needed: with literal
     divisors the verifier checks both bounds and both equations by itself.                  R2
  Checkpoints. Returning (0, 0): "postcondition not satisfied", with crow(o.0, o.1) == old(r)
  and ccol(o.0, o.1) == old(c) marked ✘. Leaving the upper half r / 8 out of the register:
  the same error on the crow clause alone. Using r instead of r % 8 for the lane's group: the
  same error on o.0 < 32 and on the crow clause. The pair in the wrong order: ✘ on o.1 < 4,
  crow and ccol.
*/
// BEGIN SPEC
// MODELS: PTX ISA, "Matrix Fragments for mma.m16n8k16", accumulator C/D: groupID = %laneid >> 2;
//   row = groupID for c0, c1 and groupID + 8 for c2, c3
spec fn crow(lane: int, i: int) -> int {
    lane / 4 + 8 * (i / 2)
}

// MODELS: same table: threadID_in_group = %laneid % 4; col = threadID_in_group * 2 + (i & 0x1)
spec fn ccol(lane: int, i: int) -> int {
    2 * (lane % 4) + i % 2
}

fn owner(r: u32, c: u32) -> (o: (u32, u32))
    requires
        r < 16,
        c < 8,
    ensures
        o.0 < 32,
        o.1 < 4,
        crow(o.0 as int, o.1 as int) == r,
        ccol(o.0 as int, o.1 as int) == c,
// END SPEC
{
    // lane = 4 * group + position in the group; register = 2 * upper half + parity
    ((r % 8) * 4 + c / 2, (r / 8) * 2 + c % 2)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Read the layout backwards: each of r and c is two digits, and each digit is one term of crow
    or ccol (R1). W1 does the same for a layout with one digit fewer.
H2. The column gives the lane's position in its group (c / 2) and the register's parity (c % 2).
    The row gives the lane's group (r % 8) and the register's upper half (r / 8). Rebuild lane
    and register from their digits and return them as a pair, lane first (R2).
H3. ((r % 8) * 4 + c / 2, (r / 8) * 2 + c % 2)
*/
