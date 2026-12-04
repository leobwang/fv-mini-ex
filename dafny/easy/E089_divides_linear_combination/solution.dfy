// E089 | Common divisors divide linear combinations | 2-3 min | divisibility, existential elimination, witness term
// GOAL
//   Prove DividesLinear: if d divides a and d divides b, then d divides a * x + b * y for all
//   integers x and y. Divides(d, n) says n == d * k for some integer k: an exists, not
//   n % d == 0, so d may be 0 or negative. Later number-theory problems reuse this definition.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · DividesLinear
  1. Name a witness for each hypothesis: an i with a == d * i, and a j with b == d * j.
     The verifier knows that such numbers exist; the such-that line gives each a name.        R1
  2. Supply ONE witness for the conclusion: assert that a * x + b * y equals d times a term
     built from i, j, x and y. The verifier multiplies both sides out by itself, but it never
     invents the term.                                                                        R2, W1
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", on ensures Divides(d, a * x + b * y). Step 1 without step 2: the same error. Step 1,
  then a witness for each piece separately (assert a * x == d * (i * x); and the same for
  b * y): both asserts verify and the same postcondition error remains. Step 2 without step 1:
  the resolution errors "unresolved identifier: i" and "… j", and nothing is verified.
*/

// BEGIN SPEC
ghost predicate Divides(d: int, n: int) { exists k :: n == d * k }

lemma DividesLinear(d: int, a: int, b: int, x: int, y: int)
  requires Divides(d, a) && Divides(d, b)
  ensures Divides(d, a * x + b * y)
// END SPEC
{
  var i :| a == d * i;
  var j :| b == d * j;
  assert a * x + b * y == d * (i * x + j * y);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. You know a == d * i for some i, but i has no name yet (R1). Then: which single number k makes
    a * x + b * y == d * k?
H2. Two such-that lines, one per Divides hypothesis (R1), then one assert that writes
    a * x + b * y as d * (a term in the new names, x and y) (R2). W1 does both, on two positions
    of a track.
H3. var i :| a == d * i;  var j :| b == d * j;  then  assert a * x + b * y == d * (...);
    To find ..., replace a by d * i and b by d * j on the left and factor out d.
*/
