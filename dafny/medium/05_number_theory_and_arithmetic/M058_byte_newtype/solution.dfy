// M058 | Byte newtype | 8-12 min | newtype, range, conversions
// GOAL
//   On the 8-bit newtype u8 (the integers 0 .. 255), implement SatAdd and SatSub (saturating:
//   a true result above 255 or below 0 is clamped to 255 or 0 instead of failing), Avg (the
//   average rounded down, with no overflow on the way), and SumSat (a byte t that is >= every
//   element of s).
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each function and method below has a SKELETON: the order in which those entries are used.

/* SKELETON · SatAdd
  1. Decide in int: compare the int sum of a and b with 255. The u8 sum a + b may not exist,
     so it cannot appear in the test.                                                         R1, R2
  2. Too big: the result is the u8 literal 255.                                               R1
  3. Otherwise: the u8 sum a + b. The test's negation is known in this branch, so the sum
     satisfies u8's constraint.                                                               R2
  Checkpoints. The test written on u8 (`a + b > 255`): "result of operation might violate
  newtype constraint for 'u8'" at that `+`. The body `a + b` with no test: the same error.
*/

// BEGIN SPEC
newtype u8 = x: int | 0 <= x < 256

function SatAdd(a: u8, b: u8): u8
  ensures SatAdd(a, b) as int == if a as int + b as int > 255 then 255 else a as int + b as int
// END SPEC
{
  if a as int + b as int > 255 then 255 else a + b
}

/* SKELETON · SatSub
  1. Compare a and b directly as u8 values: a comparison computes nothing, so it cannot leave
     the range.                                                                               R1
  2. a < b: the result is 0. Otherwise a - b, which stays in range because b <= a is known in
     that branch.                                                                             R2
  Checkpoint. The body `a - b` with no test: "result of operation might violate newtype
  constraint for 'u8'" at the `-`.
*/

// BEGIN SPEC
function SatSub(a: u8, b: u8): u8
  ensures SatSub(a, b) as int == if a < b then 0 else a as int - b as int
// END SPEC
{
  if a < b then 0 else a - b
}

/* SKELETON · Avg
  1. Widen a and b to int and add there: the sum (up to 510) is not a u8.                     R3
  2. Halve in int, then narrow the result back with `as u8` (it is at most 255).              R3
  Checkpoints. `(a + b) / 2`: "result of operation might violate newtype constraint for 'u8'"
  at the `+`. Narrowing before halving, `(a as int + b as int) as u8 / 2`: the same error at
  the `as u8`.
*/

// BEGIN SPEC
function Avg(a: u8, b: u8): u8
  ensures Avg(a, b) as int == (a as int + b as int) / 2
// END SPEC
{
  ((a as int + b as int) / 2) as u8
}

/* SKELETON · SumSat
  1. Start t at the u8 literal 0, and one loop: for i := 0 to |s|.                            R1, W1
  2. One invariant: every element already scanned is <= t. Its shape is the postcondition
     with the bound |s| replaced by i:  forall k :: 0 <= k < i ==> …                          W1
  3. In the body: add s[i] to t with SatAdd (plain t + s[i] may leave the range). SatAdd's
     result is >= t and >= s[i], so t only grows: the scanned elements stay <= t.             R2, W1
  4. After the loop, the invariant at i = |s| is the postcondition.                           W1
  Checkpoints. Without the invariant: "a postcondition could not be proved on this return
  path" (related location: the ensures). With `t := t + s[i];` in the body: "result of
  operation might violate newtype constraint for 'u8'" at that `+`.
*/

// BEGIN SPEC
method SumSat(s: seq<u8>) returns (t: u8)
  ensures forall i :: 0 <= i < |s| ==> s[i] <= t
// END SPEC
{
  t := 0;
  for i := 0 to |s|
    invariant forall k :: 0 <= k < i ==> s[k] <= t
  {
    t := SatAdd(t, s[i]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do range decisions in int and build only u8 values the verifier can show are in range (R1).
    u8 values compare directly; only arithmetic can leave the range (R2).
H2. SatAdd and SatSub: an if-then-else whose test makes the u8 operation in the other branch safe
    (R2). Avg: widen, compute, narrow (R3). SumSat: a loop calling SatAdd, with W1's invariant.
H3. SatAdd's test: a as int + b as int > 255.   Avg: ((a as int + b as int) / 2) as u8.
    SumSat: invariant forall k :: 0 <= k < i ==> s[k] <= t
*/
