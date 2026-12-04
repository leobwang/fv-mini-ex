// M065 | Euclid's lemma and CRT uniqueness | 15-20 min | Bezout certificate, witness terms, quotient witness, regrouping assert, helper lemma
// GOAL
//   Integers only. Divides(d, n) says n == d * k for some integer k (an exists, not n % d == 0).
//   m and n are coprime, shown by a Bezout certificate: integers u, v with m * u + n * v == 1.
//   Prove Euclid's lemma (EuclidLemma: if m divides n * k, then m divides k), then the uniqueness
//   half of the Chinese remainder theorem (CrtUnique: two numbers in 0 .. m * n - 1 with the same
//   remainder mod m and the same remainder mod n are equal). % is Dafny's Euclidean remainder,
//   in 0 .. m - 1 for m > 0 even for negative x (-7 % 3 == 2, -7 / 3 == -3; C gives -1 and -2).
//   Expect "out of resource" in CrtUnique before its last step: it does not mean the statement
//   is false. (Elsewhere the first error is a postcondition that could not be proved.)
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// GIVEN (proved in division_is_unique)
// Two lemmas of the mod toolkit. MulLe is here only because DivModUnique's proof calls it;
// you may not need either one.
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

/* SKELETON · EuclidLemma
  1. Name the witness of the hypothesis: a j with n * k == m * j.                            W1
  2. ONE witness for the conclusion: assert that k equals m times a term. Find the term on
     paper: k == k * 1, replace the 1 by the certificate, multiply out, and use step 1 to
     write the part that contains n * k as a multiple of m. The verifier checks that algebra
     by itself (it multiplies out and uses both equations); it never invents the term.        R1
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" on
  ensures Divides(m, k). Step 1 without step 2: the same. A wrong term in step 2: "assertion
  might not hold" on it (and no postcondition error: a failed assert is assumed afterwards).
  Step 2 without step 1: "unresolved identifier: j", and nothing is verified.
*/

// BEGIN SPEC
ghost predicate Divides(d: int, n: int) { exists k :: n == d * k }

lemma EuclidLemma(m: int, n: int, u: int, v: int, k: int)
  requires m * u + n * v == 1 && Divides(m, n * k)
  ensures Divides(m, k)
// END SPEC
{
  var j :| n * k == m * j;
  assert k == m * (k * u + j * v);
}

// m divides x - y when x and y leave the same remainder mod m.
lemma SameResidue(x: int, y: int, m: int)
  requires m > 0 && x % m == y % m
  ensures Divides(m, x - y)
{
  assert x - y == m * (x / m - y / m);
}

// A multiple of m * n strictly between -(m * n) and m * n is 0. Its own lemma: a small context.
lemma SmallMultiple(m: int, n: int, t: int, x: int, y: int)
  requires m > 0 && n > 0 && 0 <= x < m * n && 0 <= y < m * n && x - y == n * (m * t)
  ensures x == y
{
  // WHY: written as n * (m * t), the product m * n of the bounds is not a factor; regrouped, the
  // verifier sees x - y == (m * n) * t and rules out every t but 0.
  assert n * (m * t) == (m * n) * t;
}

/* SKELETON · CrtUnique
  1. x and y have the same remainder mod m, so m divides x - y; the same for n. One witness
     for each. The verifier knows x == (x / m) * m + x % m, so a witness may use quotients.
     A helper lemma of your own, called once per modulus, or one assert per modulus inline in
     CrtUnique: both verify.                                                                 R2
  2. Name the witness l of "n divides x - y". Call EuclidLemma at l: its requires "m divides
     n * l" is already known, because n * l and x - y are equal. Then name the witness t of
     its ensures. Now x - y is n times a multiple of m.                                      W1
  3. A multiple of m * n strictly between -(m * n) and m * n is 0, so x == y. The verifier
     sees that by itself only when m * n is written as ONE factor (a regrouping assert) and
     only in a small context: after steps 1-2 it runs out of resource. So write a helper
     lemma of your own, above CrtUnique (outside the spec), whose requires are the facts this
     step needs, with x - y in the form step 2 gives. Regroup inside it; call it last.       R3, R4
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" on
  ensures x == y. Steps 1-2 without the step-3 call: "Verification out of resource
  (CrtUnique)". The helper's regrouping assert written in CrtUnique instead of the call: the
  same. A step-3 helper that asks for x - y as (m * n) times t, so that the regrouping stays in
  CrtUnique: the same. Without the step-1 fact for m: "a precondition for this call could not
  be proved" on the EuclidLemma call. Inside the step-3 helper, without its regrouping assert:
  "a postcondition could not be proved on this return path" on its ensures.
*/

// BEGIN SPEC
lemma CrtUnique(m: int, n: int, u: int, v: int, x: int, y: int)
  requires m > 0 && n > 0 && m * u + n * v == 1
  requires 0 <= x < m * n && 0 <= y < m * n
  requires x % m == y % m && x % n == y % n
  ensures x == y
// END SPEC
{
  SameResidue(x, y, m);
  SameResidue(x, y, n);
  var l :| x - y == n * l;
  EuclidLemma(m, n, u, v, l);
  var t :| l == m * t;
  SmallMultiple(m, n, t, x, y);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. EuclidLemma: k == k * 1, and 1 is the certificate (R1). CrtUnique: x - y is a multiple of m
    and of n (R2); Euclid's lemma turns that into a multiple of m * n (W1); a multiple of m * n
    strictly between -(m * n) and m * n is 0 (R3), proved in a lemma of its own (R4).
H2. EuclidLemma: `var j :| n * k == m * j;` then one witness assert (R1). Two helpers:
      lemma SameResidue(x: int, y: int, m: int) requires m > 0 && x % m == y % m
        ensures Divides(m, x - y)
      lemma SmallMultiple(m: int, n: int, t: int, x: int, y: int)
        requires m > 0 && n > 0 && 0 <= x < m * n && 0 <= y < m * n && x - y == n * (m * t)
        ensures x == y
    CrtUnique: SameResidue for m and for n, name l, EuclidLemma at l, name t, SmallMultiple.
    Other splits work too; the facts each helper needs are what matter.
H3. EuclidLemma:   assert k == m * (k * u + j * v);
    SameResidue:   assert x - y == m * (x / m - y / m);
    SmallMultiple: assert n * (m * t) == (m * n) * t;   (DivModUnique(x, m * n, t, y); also works)
    CrtUnique:     SameResidue(x, y, m); SameResidue(x, y, n); var l :| x - y == n * l;
                   EuclidLemma(m, n, u, v, l); var t :| l == m * t; SmallMultiple(m, n, t, x, y);
*/
