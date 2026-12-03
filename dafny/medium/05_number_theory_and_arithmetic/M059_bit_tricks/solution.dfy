// M059 | Bit tricks | 8-12 min | bv8, bitwise operators, conversions
// GOAL
//   Implement classic bit tricks on bytes; the verifier checks them by bit-blasting.
//   LowestSetBit is banned outside the spec regions: ClearLowestSetBit's ensures mentions it, and
//   copying that ensures text as the body would verify without any bit trick.
//   No ban covers IsPowerOfTwo: copying its ensures (x in {1, 2, …, 128}) or listing the eight
//   values verifies too, but skips the exercise. Write the & test of its SKELETON.
// BANNED: LowestSetBit
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method and the two functions below each have a SKELETON: the order in which those entries
//   are used.

/* SKELETON · IsPowerOfTwo
  1. Read the ensures: x in {1, 2, 4, …, 128} is a disjunction of eight equalities, i.e.
     "exactly one bit of x is set".                                                           R1
  2. x - 1 flips the lowest set bit of x and every 0 below it; the bits above it stay.         R2
     So one & of x with x - 1 is x with its lowest set bit cleared, and a power of two has
     nothing left: test that result against 0.                                                R3
  3. One value passes the test of step 2 but is not in the set, because x - 1 wraps there.
     Rule it out in the same expression (W1 rules out two such values).                       R2
  4. Assign r that one boolean expression; no loop, no assert. Not the ensures copied
     (x in {…}) or the eight values listed (x == 1 || …): they verify but skip the trick.
  Checkpoints. Only the test of step 2 (no step 3): one error, "a postcondition could not be
  proved on this return path" (related location: the ensures). Only step 3: the same error.
  `r := x in {1, 2, 4, 8, 16, 32, 64, 128};` (the ensures text): no error, and ./check does
  not reject it either; nothing enforces step 2 here.
*/

// BEGIN SPEC
method IsPowerOfTwo(x: bv8) returns (r: bool)
  ensures r <==> x in {1, 2, 4, 8, 16, 32, 64, 128}
// END SPEC
{
  r := x != 0 && x & (x - 1) == 0;
}

/* SKELETON · LowestSetBit
  1. Read the four ensures: 0 gives 0; otherwise the result b is a single bit (R1), set in x
     (x & b == b, R3), and no bit of x below b is set (b - 1 is the mask of the bits below a
     single bit b, R1).                                                                       R1, R3
  2. Two's complement: -x == !x + 1, where !x (on a bv8) flips every bit of x. Adding 1 to !x
     carries through its trailing ones, so -x agrees with x at the lowest set bit and below
     it, and is x's complement above it.                                                      R2
     (W2 does the same carry with x + 1, on the lowest CLEAR bit.)
  3. The body is one expression: the bits set in both x and -x.                                R3
  Checkpoints. Body `x`: one error, "a postcondition could not be proved on this return path"
  (related location: the ensures with the set literal). Body `x & (x - 1)`: that error twice,
  on the set-literal ensures and on the last ensures.
*/

// BEGIN SPEC
function LowestSetBit(x: bv8): bv8
  ensures x == 0 ==> LowestSetBit(x) == 0
  ensures x != 0 ==> LowestSetBit(x) in {1, 2, 4, 8, 16, 32, 64, 128}
  ensures x != 0 ==> x & LowestSetBit(x) == LowestSetBit(x)
  ensures x & (LowestSetBit(x) - 1) == 0
// END SPEC
{
  x & -x
}

/* SKELETON · ClearLowestSetBit
  1. Read the ensures: b = LowestSetBit(x) is a bit that is set in x, so x ^ b flips it off
     and keeps every other bit: the result is x without its lowest set bit.                    R4
  2. Write it with operators on x alone (LowestSetBit is banned outside the spec regions): step 2
     of IsPowerOfTwo computes exactly this value.                                             R2, R3
  Checkpoints (after LowestSetBit verifies). Body `x` or `x - 1`: one error, "a postcondition
  could not be proved on this return path" (related location: the ensures). Body
  `x ^ LowestSetBit(x)` (the ensures text): the verifier accepts it, but ./check rejects it with
  "banned for this problem: LowestSetBit".
  Until LowestSetBit is solved, Part 3 shows no error for the stub `0` or the body `x`: the stub
  body 0 contradicts LowestSetBit's own ensures for every x != 0, so only x == 0 is checked here.
*/

// BEGIN SPEC
function ClearLowestSetBit(x: bv8): bv8
  ensures ClearLowestSetBit(x) == x ^ LowestSetBit(x)
// END SPEC
{
  x & (x - 1)
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. x - 1 flips the lowest set bit and every 0 below it, and -x == !x + 1 (R2). W1 and W2 use
    the same carries, with x + 1, on the lowest CLEAR bit.
H2. x & (x - 1) clears the lowest set bit (R2, R3); it is 0 exactly for the powers of two and for
    0, where x - 1 wraps (R2). -x keeps the lowest set bit of x and flips everything above it, so
    one & isolates that bit (R3). The ^ in ClearLowestSetBit's ensures clears a set bit (R4).
H3. x != 0 && x & (x - 1) == 0      x & -x      x & (x - 1)
*/
