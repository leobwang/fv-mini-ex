// M064 | Chinese remainder: construct the solution | 10-15 min | CRT, Bezout certificate, ModAddMul at a chosen multiplier, regrouping assert, helper called with roles swapped
// GOAL
//   Integers only. The Chinese remainder theorem for two moduli: given m, n > 0 and a Bezout
//   certificate u, v with m * u + n * v == 1 (it proves that m and n are coprime), return x with
//   0 <= x < m * n that leaves the same remainder as a modulo m and the same as b modulo n:
//   x % m == a % m and x % n == b % n (a and b may be any integers, also negative). Dafny's / and
//   % are Euclidean: x % m is in 0 .. m - 1 even for negative x (-7 / 3 == -3 and -7 % 3 == 2,
//   where C gives -2 and -1). The mod toolkit is GIVEN below. The empty body first reports that
//   x might be uninitialized; once x has a candidate value, expect "out of resource".
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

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

// Remainder by a product: t % (m * n) and t differ by a whole multiple of m.
lemma RemByProduct(t: int, m: int, n: int)
  requires m > 0 && n > 0
  ensures (t % (m * n)) % m == t % m
{
  ModAddMul(t % (m * n), (t / (m * n)) * n, m);
}

// The combination: with the certificate, a * n * v + b * m * u is a plus a multiple of m.
lemma RemOfCombination(a: int, b: int, m: int, n: int, u: int, v: int)
  requires m > 0 && m * u + n * v == 1
  ensures (a * n * v + b * m * u) % m == a % m
{
  // WHY: the verifier does not multiply the certificate by a and regroup by itself; name the form.
  assert a * n * v + b * m * u == a + (b * u - a * u) * m;
  ModAddMul(a, b * u - a * u, m);
}

/* SKELETON · Crt2
  1. The candidate. The certificate says n * v == 1 - m * u, so n * v leaves the same remainder
     as 1 modulo m and remainder 0 modulo n, and m * u the other way round. Combine a, b and these
     two products into a number t that leaves the same remainder as a modulo m and as b modulo n.
     Return x := t % (m * n): the bound 0 <= x < m * n then needs no step.                    R1
  2. Four remainder facts give the two ensures, chained through t:
       x % m == t % m  and  t % m == a % m,  and the same two for n.
     Prove each kind in a helper lemma of your own, above Crt2 (outside the spec), stated on its
     parameters. Then one helper serves both moduli: call it once as is and once with the roles
     of (a, m, u) and (b, n, v) swapped.                                                      R3
  3. Helper "remainder by a product": x and t differ by a whole multiple of m * n, which is also
     a whole multiple of m. Write that multiple as k * m and call ModAddMul at your k. The
     verifier knows the decomposition of t by m * n (R1). More than one way of writing k works.   R1
  4. Helper "the combination": substitute the certificate to write t as a + k * m. A regrouping
     assert states that form (the verifier checks it, using the requires), then one ModAddMul
     call at the same k finishes. Several k work; the assert makes any of them robust.         R2
  5. In Crt2: compute t and x, then the four helper calls.
  Checkpoints. The body without the helper calls: "Verification out of resource (Crt2)". Any one
  of the four calls missing: the same. Either helper without its ModAddMul call: "Verification
  out of resource (<helper>)". The step-4 helper without its assert: the same for some ways of
  writing k, while others verify with the call alone. A wrong k, even with the assert: out of
  resource too, so test a k in a scratch lemma with no ensures, as R2's second lemma does; there
  a wrong k gives "assertion might not hold".
*/

// BEGIN SPEC
method Crt2(a: int, b: int, m: int, n: int, u: int, v: int) returns (x: int)
  requires m > 0 && n > 0 && m * u + n * v == 1
  ensures 0 <= x < m * n && x % m == a % m && x % n == b % n
// END SPEC
{
  var t := a * n * v + b * m * u;
  x := t % (m * n);
  RemByProduct(t, m, n);
  RemByProduct(t, n, m);
  RemOfCombination(a, b, m, n, u, v);
  RemOfCombination(b, a, n, m, v, u);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. t is a times one certificate product plus b times the other (step 1). Each ensures is then two
    remainder facts chained through t; the verifier proves neither alone. Each is a ModAddMul call
    at a multiplier you choose (R1 for x versus t, R2 for t versus a), in a helper that you call a
    second time with the roles swapped (R3).
H2. t := a * n * v + b * m * u; x := t % (m * n). Two helpers:
      lemma RemByProduct(t: int, m: int, n: int) requires m > 0 && n > 0
        ensures (t % (m * n)) % m == t % m
      lemma RemOfCombination(a: int, b: int, m: int, n: int, u: int, v: int)
        requires m > 0 && m * u + n * v == 1 ensures (a * n * v + b * m * u) % m == a % m
    Each is one ModAddMul call; put the regrouping assert t == a + k * m before the second one.
H3. RemByProduct:     ModAddMul(t % (m * n), (t / (m * n)) * n, m);
    RemOfCombination: assert a * n * v + b * m * u == a + (b * u - a * u) * m;
                      ModAddMul(a, b * u - a * u, m);       ((b - a) * u works as k too)
    Crt2: RemByProduct(t, m, n); RemByProduct(t, n, m);
          RemOfCombination(a, b, m, n, u, v); RemOfCombination(b, a, n, m, v, u);
*/
