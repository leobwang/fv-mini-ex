// H033 | Uniqueness of prime factorization | 60-120 min | Euclid's lemma for primes, Bezout certificate, lemma out-parameter, induction on a sequence prefix, divisibility to remainder, cancellation
// GOAL
//   Integers only (int/nat). Divides(d, n): n == d * k for some integer k (an exists, not %).
//   IsPrime(n): n >= 2 and n % d != 0 for every d in 2 .. n - 1. % is Dafny's Euclidean
//   remainder (-7 / 3 == -3, -7 % 3 == 2; C gives -2 and -1); every divisor here is >= 2.
//   Product(s) multiplies the elements of s, peeling the LAST one; Product([]) == 1.
//   Prove FactorizationUnique: two nondecreasing sequences of primes with the same product are
//   equal. It carries {:induction false}, so the induction hypothesis is a recursive call you
//   write. GIVEN lemmas (already proved) sit between the definitions and the milestones.
//   "Out of resource" may appear along the way: it does not mean the statement is false.
//
// GUIDE
//   Entries R1–R6 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used. Each MILESTONE
//   has its own short plan.

// BEGIN SPEC
ghost predicate Divides(d: int, n: int) { exists k :: n == d * k }

ghost predicate IsPrime(n: int) { n >= 2 && forall d :: 2 <= d < n ==> n % d != 0 }

function Product(s: seq<nat>): nat { if |s| == 0 then 1 else Product(s[..|s|-1]) * s[|s|-1] }
// END SPEC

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

// GIVEN (proved in crt_uniqueness)
// The certificate m * u + n * v == 1 says m and n are coprime; then m | n * k gives m | k.
lemma EuclidLemma(m: int, n: int, u: int, v: int, k: int)
  requires m * u + n * v == 1 && Divides(m, n * k)
  ensures Divides(m, k)
{
  var j :| n * k == m * j;
  assert k == m * (k * u + j * v);
}

// GIVEN (proved here: lemma form of extended_euclid)
// Bezout(a, b, g, x, y): g > 0 divides a and b, and a * x + b * y == g (so g is their gcd).
ghost predicate Bezout(a: int, b: int, g: int, x: int, y: int) {
  g > 0 && Divides(g, a) && Divides(g, b) && a * x + b * y == g
}

lemma BezoutStep(a: int, b: int, g: int, x: int, y: int)
  requires b > 0 && b * x + (a % b) * y == g
  ensures a * y + b * (x - (a / b) * y) == g
{
  assert a == (a / b) * b + a % b;
}

lemma {:induction false} BezoutExists(a: nat, b: nat)
  requires a > 0 || b > 0
  ensures exists g: nat, x: int, y: int :: Bezout(a, b, g, x, y)
  decreases b
{
  if b == 0 {
    assert a == a * 1 && b == a * 0;
    assert Bezout(a, b, a, 1, 0);
  } else {
    BezoutExists(b, a % b);
    var g: nat, x: int, y: int :| Bezout(b, a % b, g, x, y);
    BezoutStep(a, b, g, x, y);
    var i :| b == g * i;
    var j :| a % b == g * j;
    assert a == g * ((a / b) * i + j);
    assert Bezout(a, b, g, y, x - (a / b) * y);
  }
}

// MILESTONE (optional: change or delete)
// A positive divisor of a prime is 1 or the prime itself.
// Plan: name the witness k of Divides(g, p). In the case 2 <= g < p, the GIVEN DivModUnique turns
// that equation into a remainder fact, which IsPrime(p) contradicts (R1, W1). The other cases
// need no step.
// Checkpoint. Without the DivModUnique call: "a postcondition could not be proved on this return
// path", on ensures g == 1 || g == p.
lemma DivisorOfPrime(g: int, p: int)
  requires g > 0 && IsPrime(p) && Divides(g, p)
  ensures g == 1 || g == p
{
  var k :| p == g * k;
  if 2 <= g < p {
    DivModUnique(p, g, k, 0);
  }
}

// MILESTONE (optional: change or delete)
// Euclid's lemma for primes: a prime that divides a product divides one of the factors.
// Plan: BezoutExists(p, a), then name its g, x, y (R2). g divides p, so DivisorOfPrime says g is 1
// or p. If g == p, then p divides a and you are done. If g == 1, the certificate p * x + a * y == 1
// is what the GIVEN EuclidLemma needs.
// Checkpoints. Without the DivisorOfPrime call, or without the EuclidLemma call: "a postcondition
// could not be proved on this return path", on ensures Divides(p, a) || Divides(p, b).
lemma EuclidPrime(p: nat, a: nat, b: nat)
  requires IsPrime(p) && Divides(p, a * b)
  ensures Divides(p, a) || Divides(p, b)
{
  BezoutExists(p, a);
  var g: nat, x: int, y: int :| Bezout(p, a, g, x, y);
  DivisorOfPrime(g, p);
  if g == 1 {
    EuclidLemma(p, a, x, y, b);
  }
}

// MILESTONE (optional: change or delete)
// A prime that divides a product of primes is one of them; j is its position (a witness you return).
// Plan: s == [] contradicts the requires (a prime does not divide Product([]) == 1), with no step.
// Otherwise split s into its prefix and its last element x: Product(s) is Product(prefix) * x, so
// EuclidPrime says p divides one of the two. Prefix: the recursive call on the prefix returns the
// position (R3). x: DivisorOfPrime says p == x, at position |s| - 1.
// Checkpoints. Without the EuclidPrime call: "a precondition for this call could not be proved"
// at the DivisorOfPrime call, on Divides(g, p): nothing says p divides x. Without the recursive
// call: "a postcondition could not be proved on this return path", on
// ensures j < |s| && s[j] == p, and "out-parameter 'j', which is subject to definite-assignment
// rules, might be uninitialized at this return point".
lemma {:induction false} PrimeInProduct(p: nat, s: seq<nat>) returns (j: nat)
  requires IsPrime(p) && (forall i :: 0 <= i < |s| ==> IsPrime(s[i])) && Divides(p, Product(s))
  ensures j < |s| && s[j] == p
{
  var t, x := s[..|s| - 1], s[|s| - 1];
  EuclidPrime(p, Product(t), x);
  if Divides(p, Product(t)) {
    j := PrimeInProduct(p, t);
  } else {
    DivisorOfPrime(p, x);
    j := |s| - 1;
  }
}

// One nonlinear fact on bare variables: inside FactorizationUnique it runs out of resource.
lemma Cancel(a: int, b: int, c: int)
  requires c > 0 && a * c == b * c
  ensures a == b
{
}

/* SKELETON · FactorizationUnique
  Prove the three milestones above first, or your own versions of them.
  1. Empty cases: if fs or gs is empty, end that path with `return;`. Both empty: equal. One
     empty: the other product would be 1, and the verifier rules that out by itself here.
  2. Otherwise name the last elements, p of fs and q of gs, and the two prefixes (the sequences
     without their last element).
  3. p divides Product(gs), which is Product(fs). Divides is an exists, so give its witness:
     Product(fs) unfolds to Product(prefix) * p, while Divides wants p first.                  R4
  4. PrimeInProduct puts p at some position of gs; gs is sorted, so p is at most q, the last
     element. The same argument the other way gives q at most p, so p == q.                    R5
  5. Cancel the common last factor from the two products: a helper lemma of your own, above
     this lemma (outside the spec), on bare variables. It needs an empty body; the equality
     form and the <= form (called twice) both work.                                            R6
  6. The induction hypothesis: call FactorizationUnique on the two prefixes. With equal
     prefixes and p == q, the verifier sees fs == gs by itself.                                R3
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", on
  ensures fs == gs. Without step 3's witness: "a precondition for this call could not be
  proved" at the PrimeInProduct call, on Divides(p, Product(s)). Without step 5's call:
  "Verification out of resource (FactorizationUnique)". Without step 6: the postcondition error
  of the empty body. Without the second PrimeInProduct call of step 4 (q in fs): the same
  postcondition error, and "a precondition for this call could not be proved" at your cancel
  call.
*/

// BEGIN SPEC
lemma {:induction false} FactorizationUnique(fs: seq<nat>, gs: seq<nat>)
  requires (forall i :: 0 <= i < |fs| ==> IsPrime(fs[i])) && (forall i :: 0 <= i < |gs| ==> IsPrime(gs[i]))
  requires (forall i, j :: 0 <= i < j < |fs| ==> fs[i] <= fs[j]) && (forall i, j :: 0 <= i < j < |gs| ==> gs[i] <= gs[j])
  requires Product(fs) == Product(gs)
  ensures fs == gs
// END SPEC
{
  if |fs| == 0 || |gs| == 0 {
    return;
  }
  var fs', p := fs[..|fs| - 1], fs[|fs| - 1];
  var gs', q := gs[..|gs| - 1], gs[|gs| - 1];
  // WHY: Product(fs) unfolds to Product(fs') * p; Divides(p, _) needs the witness in p * k shape.
  assert Product(fs) == p * Product(fs');
  var j := PrimeInProduct(p, gs);
  assert Product(gs) == q * Product(gs');
  var i := PrimeInProduct(q, fs);
  Cancel(Product(fs'), Product(gs'), p);
  FactorizationUnique(fs', gs');
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Induction on the sequences, peeling the LAST element of each (Product peels it too). The
    largest prime of fs must be in gs (PrimeInProduct), and sortedness makes it gs's largest
    (R5). Cancel it from both products (R6) and call the lemma on the prefixes (R3).
H2. DivisorOfPrime: var k :| ...; then DivModUnique at (p, g, k, 0) when 2 <= g < p (R1, W1).
    EuclidPrime: BezoutExists(p, a); var g: nat, x: int, y: int :| Bezout(p, a, g, x, y); then
    DivisorOfPrime(g, p), and EuclidLemma(p, a, x, y, b) when g == 1 (R2). PrimeInProduct:
    EuclidPrime(p, Product(t), x) on the prefix t and last x, then recurse or take |s| - 1.
    Main: the witness assert Product(fs) == p * Product(fs') (R4), PrimeInProduct both ways.
H3. lemma Cancel(a: int, b: int, c: int) requires c > 0 && a * c == b * c ensures a == b { }
    if |fs| == 0 || |gs| == 0 { return; }
    var fs', p := fs[..|fs| - 1], fs[|fs| - 1];
    var gs', q := gs[..|gs| - 1], gs[|gs| - 1];
    assert Product(fs) == p * Product(fs');
    var j := PrimeInProduct(p, gs);
    assert Product(gs) == q * Product(gs');
    var i := PrimeInProduct(q, fs);
    Cancel(Product(fs'), Product(gs'), p);
    FactorizationUnique(fs', gs');
*/
