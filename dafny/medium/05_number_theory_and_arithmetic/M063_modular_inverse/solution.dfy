// M063 | Modular inverse | 15-20 min | method call, Option result, forall statement, Bezout certificate, Euclidean %
// GOAL
//   Integers only. For m >= 2, an inverse of a modulo m is an integer x with (a * x) % m == 1.
//   ModInverse returns r == Some(i) with 0 <= i < m an inverse, or r == None, and then no integer
//   x is an inverse. Option<T> is None or Some(v); r.Some? says which, and r.value is v. Divides(d, n)
//   means n == d * k for some integer k (d may be 0 or negative). The GIVEN ExtGcd(a, m) returns
//   g (the gcd of a and m: g > 0 divides both, and every common divisor divides g) and a Bezout
//   certificate u, v with a * u + m * v == g. Dafny's / and % are Euclidean: x % m is in
//   0 .. m - 1 even for negative x (-7 / 3 == -3 and -7 % 3 == 2; C gives -2 and -1). The GIVEN
//   mod toolkit is M060's. Expect "out of resource" as the first error.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//   W1 combines them in the SKELETON's order on other objects.
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// Case g == 1: u % m is still an inverse, because a * (u % m) is 1 plus a multiple of m.
lemma InverseCase(a: nat, m: nat, u: int, v: int)
  requires m >= 2 && a * u + m * v == 1
  ensures (a * (u % m)) % m == 1
{
  // WHY: a * (u % m) == a * u - a * (u / m) * m == 1 + (-v - a * (u / m)) * m; the verifier
  // checks that algebra once it is told the multiple, but never finds the multiple itself.
  ModAddMul(1, -v - a * (u / m), m);
}

// Case g >= 2, for one x: g divides (a * x) % m, a combination of a and m, so it is not 1.
lemma NoInverseAt(a: nat, m: nat, g: int, x: int)
  requires m >= 2 && g >= 2 && Divides(g, a) && Divides(g, m)
  ensures (a * x) % m != 1
{
  DividesLinear(g, a, m, x, -((a * x) / m));
}

/* SKELETON · ModInverse
  1. Call the GIVEN ExtGcd. Afterwards you know its ensures about the three results, and
     nothing about how it computed them.                                                      R1
  2. Branch on whether g is 1, and assign r in each branch: Some(…) in one, None in the other.
     On each path only the ensures of that constructor is a real goal.                        R2
  3. g == 1: the answer is the certificate's coefficient of a, normalized into 0 .. m - 1. That
     it is a nat below m is known. That it is still an inverse is not: write a times it as 1
     plus a multiple of m (the certificate gives you the pieces) and call a GIVEN toolkit lemma
     at that multiple. More than one call works (another first argument, or the multiple
     written differently); if yours runs out of resource, add the decomposition `assert` of
     M060's R4, which also checks your multiple.                                              R6
  4. g != 1: ExtGcd says g > 0, so g >= 2. Prove the forall of the second ensures with a
     forall statement over x.                                                                 R3
     In its body, put "g divides (a * x) % m" in context with one GIVEN DividesLinear call:
     that remainder is a combination of a and m, with the quotient by m in one coefficient.  R4
     With g >= 2, the verifier then rules out the value 1 by itself.                         R5
  5. Give each of steps 3 and 4 its own helper lemma above ModInverse (outside the spec), for
     ONE x in step 4, and call it. Inline, the method has too much to search at once.         W1
  Checkpoints. Empty body: three errors "a postcondition could not be proved on this return
  path", one per ensures clause (on `r.value < m`, on `(a * r.value) % m == 1` and on
  `forall x: int :: (a * x) % m != 1`), and "out-parameter 'r', which is subject to
  definite-assignment rules, might be uninitialized at this return point". Steps 1–4 written
  inline, with no helper lemma: "Verification out of resource (ModInverse)". Without the call
  of step 3, or without the forall statement of step 4: the same. The step-3 helper with an
  empty body, or with a wrong multiple: "Verification out of resource (<helper>)"; with a wrong
  multiple in the decomposition `assert`: "assertion might not hold" on it. The step-4 helper
  with an empty body: "Verification out of resource (<helper>)". Some(u) in place of the
  normalized value: "a postcondition could not be proved on this return path" on
  `r.value < m`, and "value of expression (of type 'Option<int>') is not known to be an
  instance of type 'Option<nat>'".
*/

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

method ModInverse(a: nat, m: nat) returns (r: Option<nat>)
  requires m >= 2
  ensures r.Some? ==> r.value < m && (a * r.value) % m == 1
  ensures r.None? ==> forall x: int :: (a * x) % m != 1
// END SPEC
{
  var g, u, v := ExtGcd(a, m);
  if g == 1 {
    InverseCase(a, m, u, v);
    r := Some(u % m);
  } else {
    forall x: int ensures (a * x) % m != 1 {
      NoInverseAt(a, m, g, x);
    }
    r := None;
  }
}

// GIVEN (proved in division_is_unique)
lemma MulLe(a: int, b: int, c: int)
  requires a <= b && c >= 0
  ensures a * c <= b * c
{
}

lemma DivModUnique(x: int, m: int, q: int, r: int)
  requires m > 0 && 0 <= r < m && x == q * m + r
  ensures x / m == q && x % m == r
{
  if q > x / m {
    MulLe(x / m + 1, q, m);
  } else if q < x / m {
    MulLe(q + 1, x / m, m);
  }
}

lemma ModAddMul(a: int, k: int, m: int)
  requires m > 0
  ensures (a + k * m) % m == a % m
{
  DivModUnique(a + k * m, m, a / m + k, a % m);
}

lemma ModMul(a: int, b: int, m: int)
  requires m > 0
  ensures (a * b) % m == ((a % m) * (b % m)) % m
{
  var qa, ra, qb, rb := a / m, a % m, b / m, b % m;
  var k := qa * b + ra * qb;
  assert a * b == ra * rb + k * m;
  ModAddMul(ra * rb, k, m);
}

// GIVEN (proved in divides_linear_combination)
ghost predicate Divides(d: int, n: int) { exists k :: n == d * k }

lemma DividesLinear(d: int, a: int, b: int, x: int, y: int)
  requires Divides(d, a) && Divides(d, b)
  ensures Divides(d, a * x + b * y)
{
  var i :| a == d * i;
  var j :| b == d * j;
  assert a * x + b * y == d * (i * x + j * y);
}

// GIVEN (proved in extended_euclid)
method ExtGcd(a: nat, b: nat) returns (g: nat, x: int, y: int)
  requires a > 0 || b > 0
  ensures g > 0 && Divides(g, a) && Divides(g, b)
  ensures a * x + b * y == g
  ensures forall d :: Divides(d, a) && Divides(d, b) ==> Divides(d, g)
  decreases b
{
  if b == 0 {
    g, x, y := a, 1, 0;
    assert a == a * 1;
    assert 0 == a * 0;
  } else {
    var g', x', y' := ExtGcd(b, a % b);
    g, x, y := g', y', x' - (a / b) * y';
    assert a * x + b * y == g;
    DividesLinear(g, b, a % b, a / b, 1);
  }
  forall d | Divides(d, a) && Divides(d, b) ensures Divides(d, g) {
    DividesLinear(d, a, b, x, y);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. ExtGcd hands you a certificate a * u + m * v == g (R1). Branch on g (R2). If g == 1, u % m
    is the candidate: show it is still an inverse (R6). If not, a forall statement (R3) whose
    body shows that g divides each remainder (a * x) % m (R4); g >= 2 does the rest (R5).
H2. One helper lemma per case, above ModInverse (W1):
      lemma InverseCase(a: nat, m: nat, u: int, v: int)
        requires m >= 2 && a * u + m * v == 1  ensures (a * (u % m)) % m == 1
      lemma NoInverseAt(a: nat, m: nat, g: int, x: int)
        requires m >= 2 && g >= 2 && Divides(g, a) && Divides(g, m)  ensures (a * x) % m != 1
    For the first: u % m == u - (u / m) * m and a * u == 1 - m * v, so a * (u % m) is 1 plus
    a multiple of m; ModAddMul at that multiple. For the second: (a * x) % m is a * x minus
    m times the quotient (a * x) / m; DividesLinear with those coefficients.
H3. InverseCase: ModAddMul(1, -v - a * (u / m), m);  (one call that works. Another:
      assert a * (u % m) + (a * (u / m) + v) * m == 1;  ModAddMul(a * (u % m), a * (u / m) + v, m);)
    NoInverseAt: DividesLinear(g, a, m, x, -((a * x) / m));
    ModInverse: var g, u, v := ExtGcd(a, m);
      if g == 1 { InverseCase(a, m, u, v); r := Some(u % m); }
      else { forall x: int ensures (a * x) % m != 1 { NoInverseAt(a, m, g, x); } r := None; }
*/
