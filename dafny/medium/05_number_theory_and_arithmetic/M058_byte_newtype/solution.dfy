// M058 | Byte newtype | 8-12 min | newtype, range, conversions
// GOAL
//   On the 8-bit newtype u8 (the integers 0 .. 255), implement SatAdd and SatSub (saturating:
//   a true result above 255 or below 0 is clamped to 255 or 0 instead of failing), Avg (the
//   average rounded down, with no overflow on the way), and SumSat (the sum of the bytes of s,
//   saturated at 255). Sum(s) is that true sum, as an int; it is ghost, so it can appear in
//   invariants and asserts but cannot compute t.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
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
  2. One invariant: t is the saturated sum of the elements scanned so far. Its shape is the
     postcondition with s replaced by the scanned prefix s[..i].                              W1
  3. In the body, first unfold Sum one element: assert that s[..i + 1] without its last
     element is s[..i]. Then add s[i] to t with SatAdd (plain t + s[i] may leave the range).
     Once the true sum passes 255, t stays 255: the elements are never negative.             R4, R2, W1
  4. After the loop the invariant speaks of s[..|s|]: assert that it is s.                   W1
  Checkpoints. Without the invariant: "a postcondition could not be proved on this return
  path" (related location: the ensures). Without the assert of step 3: "this invariant could
  not be proved to be maintained by the loop". Without the assert of step 4: "a postcondition
  could not be proved on this return path". With `t := t + s[i];` in the body: "result of
  operation might violate newtype constraint for 'u8'" at that `+`.
*/

// BEGIN SPEC
ghost function Sum(s: seq<u8>): int
{
  if |s| == 0 then 0 else Sum(s[..|s| - 1]) + s[|s| - 1] as int
}

method SumSat(s: seq<u8>) returns (t: u8)
  ensures t as int == if Sum(s) > 255 then 255 else Sum(s)
// END SPEC
{
  t := 0;
  for i := 0 to |s|
    invariant t as int == if Sum(s[..i]) > 255 then 255 else Sum(s[..i])
  {
    assert s[..i + 1][..i] == s[..i];  // WHY: so Sum(s[..i + 1]) unfolds to Sum(s[..i]) + s[i]
    t := SatAdd(t, s[i]);
  }
  assert s[..|s|] == s;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do range decisions in int and build only u8 values the verifier can show are in range (R1).
    u8 values compare directly; only arithmetic can leave the range (R2).
H2. SatAdd and SatSub: an if-then-else whose test makes the u8 operation in the other branch safe
    (R2). Avg: widen, compute, narrow (R3). SumSat: a loop calling SatAdd, with an invariant on
    Sum(s[..i]) and W1's two slice asserts (R4).
H3. SatAdd's test: a as int + b as int > 255.   Avg: ((a as int + b as int) / 2) as u8.
    SumSat: invariant t as int == if Sum(s[..i]) > 255 then 255 else Sum(s[..i])
*/
