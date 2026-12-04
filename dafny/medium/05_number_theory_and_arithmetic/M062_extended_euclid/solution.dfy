// M062 | Extended Euclid (Bezout coefficients) | 15-20 min | recursive method, multiple out-parameters, Bezout certificate, GIVEN lemma, forall statement
// GOAL
//   Integers only. Return g = gcd(a, b) together with Bezout coefficients: integers x, y (either
//   may be negative) with a * x + b * y == g. Divides(d, n) says n == d * k for some integer k: an
//   exists, not n % d == 0, so d may be 0 or negative. "g is the gcd" is stated as: g > 0 divides
//   a and b, and every common divisor d of a and b divides g. Recurse on (b, a % b). The clause
//   `decreases b` is frozen: Dafny's default measure (a, b) need not drop, because the first call
//   can swap a smaller a with a larger b. Dafny's / and % are Euclidean (-7 / 3 == -3,
//   -7 % 3 == 2; C gives -2 and -1); here a, b >= 0, so a % b is the usual remainder.
//   DividesLinear (d divides a and b, so it divides a * x + b * y) is GIVEN, already proved.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//   W1: R1 and R4 combined on other objects, in the order the SKELETON uses them.
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// GIVEN (proved in divides_linear_combination)
lemma DividesLinear(d: int, a: int, b: int, x: int, y: int)
  requires Divides(d, a) && Divides(d, b)
  ensures Divides(d, a * x + b * y)
{
  var i :| a == d * i;
  var j :| b == d * j;
  assert a * x + b * y == d * (i * x + j * y);
}

/* SKELETON · ExtGcd
  1. Base case b == 0: the answer is a itself, with coefficients that make a * x + 0 * y == a.
     Supply "a divides a" and "a divides 0", each by asserting its defining equation with the
     witness k written out. The verifier never invents k, not even 1 or 0.         (Assumed)
  2. Otherwise one recursive call on (b, a % b), binding its three results to new names. Its
     requires holds because b > 0. Termination is the frozen `decreases b`: a % b < b.  R1, R2, W1
  3. Compute x and y from the call's coefficients: in the call's identity, replace a % b by
     a - (a / b) * b and collect what multiplies a and what multiplies b. Then assert
     a * x + b * y == g on the next line, so a wrong formula fails there.          R1
  4. g divides a: the call says g divides b and a % b, and a == b * (a / b) + a % b is known.
     Either one call of the GIVEN lemma, at arguments whose combination is that sum, or unpack
     both witnesses with :| and repack them. Both verify.                          R3
  5. Every common divisor divides g: a forall statement over d whose body calls the GIVEN lemma
     at d. g is a combination of a and b (step 3), so nothing else about d is needed. It may go
     after the if (both paths) or in the recursive branch only; the base case needs nothing.  R4, W1
  Checkpoints. Empty body: eight errors, of which ./check shows the first five (Dafny's default
  --error-limit 5). "a postcondition could not be proved on this return path" on each conjunct of
  ensures g > 0 && Divides(g, a) && Divides(g, b), on ensures a * x + b * y == g and on the
  ensures forall; and "out-parameter 'x', which is subject to definite-assignment rules, might be
  uninitialized at this return point" (and 'g', 'y'). No ensures holds for free.
  Without either witness of step 1, or without step 4: one error, "a postcondition could not be
  proved on this return path" on ensures g > 0 && Divides(g, a) && Divides(g, b). Without step 5:
  "Verification out of resource (ExtGcd)". A wrong formula in step 3: "assertion might not hold"
  on the assert; with the assert deleted, "Verification out of resource (ExtGcd)" instead.
*/

// BEGIN SPEC
ghost predicate Divides(d: int, n: int) { exists k :: n == d * k }

method ExtGcd(a: nat, b: nat) returns (g: nat, x: int, y: int)
  requires a > 0 || b > 0
  ensures g > 0 && Divides(g, a) && Divides(g, b)
  ensures a * x + b * y == g
  ensures forall d :: Divides(d, a) && Divides(d, b) ==> Divides(d, g)
  decreases b
// END SPEC
{
  if b == 0 {
    g, x, y := a, 1, 0;
    assert a == a * 1;
    assert 0 == a * 0;
  } else {
    var g', x', y' := ExtGcd(b, a % b);
    // WHY: b * x' + (a % b) * y' == g with a % b == a - (a / b) * b regroups to a * y' + b * (...).
    // The assert checks the formula on its own line; a wrong one would make the whole method run
    // out of resource instead.
    g, x, y := g', y', x' - (a / b) * y';
    assert a * x + b * y == g;
    DividesLinear(g, b, a % b, a / b, 1);
  }
  forall d | Divides(d, a) && Divides(d, b) ensures Divides(d, g) {
    DividesLinear(d, a, b, x, y);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. b == 0 is the base case (gcd(a, 0) = a); otherwise recurse on (b, a % b), as in Euclid. The
    recursive call's ensures are your induction hypothesis (R1): g' divides b and a % b, and
    b * x' + (a % b) * y' == g' for the coefficients it returns. W1 has the same order of steps.
H2. New coefficients: substitute a % b == a - (a / b) * b and regroup by a and by b; assert the
    identity right after. g divides a: the GIVEN lemma at a combination of b and a % b that
    equals a (R3). The last ensures: a forall statement calling the GIVEN lemma at each d with
    the final x, y (R4).
H3. Base: g, x, y := a, 1, 0; assert a == a * 1; assert 0 == a * 0;
    Step: var g', x', y' := ExtGcd(b, a % b);  g, x, y := g', y', x' - (a / b) * y';
    then DividesLinear(g, b, a % b, a / b, 1);  and after the if:
    forall d | Divides(d, a) && Divides(d, b) ensures Divides(d, g) { DividesLinear(d, a, b, x, y); }
*/
