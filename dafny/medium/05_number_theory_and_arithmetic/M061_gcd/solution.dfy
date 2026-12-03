// M061 | GCD by Euclid | 15-20 min | divisibility, % lemma, invariant over all divisors [R13]
// GOAL
//   Compute gcd(a, b) by Euclid's algorithm. The spec: g divides both, and every common divisor
//   divides g (no recursive gcd function is given).
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Gcd
  1. Two variables x, y := a, b and one loop `while y != 0` whose body ends with
     x, y := y, x % y. The answer is x when the loop stops. (Dafny guesses `decreases y`.)
  2. One invariant: the common divisors of (x, y) are exactly those of (a, b), for every d.
       shape:  forall d :: (d divides x and y) <==> (d divides a and b)                 W2
  3. A helper lemma of your own, outside the spec, for ONE d and one pass (y > 0):
     d divides x and y  <==>  d divides y and x % y.  One `if` per direction:
       unpack the two divisibility facts of the left side with `:|`                     R2
       repack the right side with an explicit witness in those names; the verifier
       knows x == y * (x / y) + x % y, so the quotient x / y may appear in it           R1
     (W1 is the same shape on another relation.)
  4. In the loop body, BEFORE the update: a forall statement over every d that calls
     the helper at d. That keeps the invariant of step 2.                                R3
  5. After the loop y == 0. Use the invariant at d = x: supply "x divides x" and
     "x divides 0", each with its witness (1 and 0), then g := x.                       R4, R1
  Checkpoints. Without the step-4 forall statement: one error, "this invariant could not be
  proved to be maintained by the loop", on the invariant. Without either fact of step 5: two
  errors, "a postcondition could not be proved on this return path", both on the first ensures
  (Divides(g, a) and Divides(g, b)). In the helper, without the repack of one direction: "a
  postcondition could not be proved" on the helper's ensures. Without the invariant: three
  postcondition errors (both conjuncts of the first ensures, and the second ensures).
*/

// BEGIN SPEC
ghost predicate Divides(d: int, n: int) { exists k :: n == d * k }

method Gcd(a: nat, b: nat) returns (g: nat)
  ensures Divides(g, a) && Divides(g, b)
  ensures forall d :: Divides(d, a) && Divides(d, b) ==> Divides(d, g)
// END SPEC
{
  var x, y := a, b;
  while y != 0
    invariant forall d :: Divides(d, x) && Divides(d, y) <==> Divides(d, a) && Divides(d, b)
    decreases y
  {
    forall d ensures Divides(d, x) && Divides(d, y) <==> Divides(d, y) && Divides(d, x % y) {
      ModStep(x, y, d);
    }
    x, y := y, x % y;
  }
  assert Divides(x, x) by { assert x == x * 1; }
  assert Divides(x, 0) by { assert 0 == x * 0; }
  g := x;
}

lemma ModStep(x: nat, y: nat, d: int)
  requires y > 0
  ensures Divides(d, x) && Divides(d, y) <==> Divides(d, y) && Divides(d, x % y)
{
  var q, r := x / y, x % y;   // names only: the verifier already knows x == y * q + r
  if Divides(d, x) && Divides(d, y) {
    var i :| x == d * i;
    var j :| y == d * j;
    assert r == d * (i - j * q);
  }
  if Divides(d, y) && Divides(d, r) {
    var j :| y == d * j;
    var k :| r == d * k;
    assert x == d * (j * q + k);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Loop x, y := y, x % y until y == 0; the answer is x. What stays the same on every pass?
    Look at W2: its invariant is about every value t at once.
H2. The set of common divisors of (x, y) never changes (the invariant shape of W2). Prove one pass
    for a single d in a helper lemma, each direction by unpacking (R2) and repacking with a witness
    (R1), as in W1; lift it to all d with a forall statement in the loop body (R3). At the end use
    the invariant at d = x (R4): x divides x (witness 1) and x divides 0 (witness 0).
H3. invariant forall d :: Divides(d, x) && Divides(d, y) <==> Divides(d, a) && Divides(d, b)
    lemma ModStep(x: nat, y: nat, d: int) requires y > 0
      ensures Divides(d, x) && Divides(d, y) <==> Divides(d, y) && Divides(d, x % y)
    (forward repack: from x == d * i and y == d * j, x % y == d * (i - j * (x / y)))
*/
