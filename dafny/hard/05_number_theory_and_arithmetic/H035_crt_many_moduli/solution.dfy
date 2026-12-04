// H035 | Chinese remainder for k pairwise-coprime moduli | 60-90 min | CRT, running product over a prefix, compiled vs ghost certificate, two-witness exists, induction on a sequence prefix, forall statement, GIVEN method
// GOAL
//   Integers only. ms is a sequence of moduli, each >= 2, that are pairwise coprime:
//   Coprime(a, b) says a * u + b * v == 1 for some integers u, v (a Bezout certificate; it is an
//   exists, so u and v are ghost). Prod(ms) multiplies the moduli (Prod([]) == 1), peeling the
//   LAST one. CrtAll returns x with 0 <= x < Prod(ms) and x % ms[i] == rs[i] % ms[i] for every i
//   (the rs may be any integers, also negative): the Chinese remainder theorem for k moduli,
//   built in one loop from the GIVEN two-moduli Crt2. Dafny's / and % are Euclidean: x % m is in
//   0 .. m - 1 even for negative x (-7 / 3 == -3 and -7 % 3 == 2, where C gives -2 and -1).
//   Divides(d, n) says n == d * k for some integer k (an exists, not %; d may be 0 or negative).
//   GIVEN below, already proved: the mod toolkit, DividesLinear, ExtGcd (gcd and Bezout
//   coefficients as compiled values) and Crt2 with its two helpers. Two milestones carry
//   {:induction false}: Dafny's automatic induction is off there, so the induction hypothesis is
//   a recursive call you write. Expect "out of resource" as the first error: it does not mean the
//   statement is false.
//
// GUIDE
//   Entries R1–R5 and W1 (R5's forall statement inside R4's loop): one per construct, each an
//   experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used. Each MILESTONE
//   has its own short plan.

// BEGIN SPEC
ghost predicate Coprime(a: int, b: int) { exists u, v :: a * u + b * v == 1 }

function Prod(ms: seq<int>): int { if |ms| == 0 then 1 else Prod(ms[..|ms| - 1]) * ms[|ms| - 1] }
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

// GIVEN (proved in crt_two_moduli)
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
  assert a * n * v + b * m * u == a + (b * u - a * u) * m;
  ModAddMul(a, b * u - a * u, m);
}

method Crt2(a: int, b: int, m: int, n: int, u: int, v: int) returns (x: int)
  requires m > 0 && n > 0 && m * u + n * v == 1
  ensures 0 <= x < m * n && x % m == a % m && x % n == b % n
{
  var t := a * n * v + b * m * u;
  x := t % (m * n);
  RemByProduct(t, m, n);
  RemByProduct(t, n, m);
  RemOfCombination(a, b, m, n, u, v);
  RemOfCombination(b, a, n, m, v, u);
}

// MILESTONE (optional: change or delete)
// Coprime to c twice gives coprime to c for the product.
// Plan: name both certificates of the requires, each with one `:|` that binds two variables
// (R1). Multiply the two equations: a * b times some U, plus c times some V, is 1. State that
// as a witness assert with your U and V; the verifier checks the algebra but never finds the
// terms. More than one V works.
// Checkpoint. Without the witness assert: "a postcondition could not be proved on this return
// path", on ensures Coprime(a * b, c).
lemma CoprimeProduct(a: int, b: int, c: int)
  requires Coprime(a, c) && Coprime(b, c)
  ensures Coprime(a * b, c)
{
  var u1, v1 :| a * u1 + c * v1 == 1;
  var u2, v2 :| b * u2 + c * v2 == 1;
  assert (a * b) * (u1 * u2) + c * (v1 + v2 - c * v1 * v2) == 1;
}

// MILESTONE (optional: change or delete)
// A product of numbers that are each coprime to c is coprime to c.
// Plan: induction on s, peeling the last element as Prod does. Empty s: Prod(s) is 1, and
// Coprime(1, c) needs a witness assert (R1). Otherwise the recursive call on the prefix (R2),
// then CoprimeProduct on the prefix's product and the last element.
// Checkpoints. Without the empty case's witness: "a postcondition could not be proved on this
// return path", on ensures Coprime(Prod(s), c). Without the recursive call: "a precondition for
// this call could not be proved" at the CoprimeProduct call. Without the CoprimeProduct call:
// the postcondition error.
lemma {:induction false} ProdCoprime(s: seq<int>, c: int)
  requires forall j :: 0 <= j < |s| ==> Coprime(s[j], c)
  ensures Coprime(Prod(s), c)
{
  if |s| == 0 {
    assert 1 * 1 + c * 0 == 1;
  } else {
    ProdCoprime(s[..|s| - 1], c);
    CoprimeProduct(Prod(s[..|s| - 1]), s[|s| - 1], c);
  }
}

// MILESTONE (optional: change or delete)
// A positive common divisor of two coprime numbers is 1: so the g that ExtGcd returns is 1.
// Plan: name the certificate of Coprime(a, b) (R1). One GIVEN DividesLinear call at that
// certificate puts "g divides 1" in context; with g > 0 the verifier concludes g == 1 by itself.
// Checkpoint. Without the DividesLinear call: "Verification out of resource (GcdIsOne)".
lemma GcdIsOne(a: int, b: int, g: int)
  requires g > 0 && Divides(g, a) && Divides(g, b) && Coprime(a, b)
  ensures g == 1
{
  var u, v :| a * u + b * v == 1;
  DividesLinear(g, a, b, u, v);
}

// MILESTONE (optional: change or delete)
// Every modulus in the prefix ms[..i] divides the prefix's product.
// Plan: induction on i. First the extensionality step that lets Prod(ms[..i]) unfold to
// Prod(ms[..i - 1]) * ms[i - 1] (prefix_sums' unfolding step, R4's first step). If j is the last
// index i - 1, give the witness. Otherwise the recursive call at i - 1 (R2) gives a witness for
// the shorter prefix: name it with `:|` and give the new witness from it.
// Checkpoints. Without the extensionality step: "assertion might not hold" on both witness
// asserts. Without the recursive call: "cannot establish the existence of LHS values that
// satisfy the such-that predicate" at the `:|`. Without a witness assert: "a postcondition could
// not be proved on this return path", on ensures Divides(ms[j], Prod(ms[..i])).
lemma {:induction false} FactorOfPrefix(ms: seq<int>, i: nat, j: nat)
  requires j < i <= |ms|
  ensures Divides(ms[j], Prod(ms[..i]))
{
  assert ms[..i][..i - 1] == ms[..i - 1];
  if j == i - 1 {
    assert Prod(ms[..i]) == ms[j] * Prod(ms[..i - 1]);
  } else {
    FactorOfPrefix(ms, i - 1, j);
    var k :| Prod(ms[..i - 1]) == ms[j] * k;
    assert Prod(ms[..i]) == ms[j] * (k * ms[i - 1]);
  }
}

// MILESTONE (optional: change or delete)
// Equal remainders modulo M give equal remainders modulo any factor m of M.
// Plan: name the witness k of Divides(m, M), so M == m * k; k > 0 then follows by itself. The
// GIVEN RemByProduct is stated for a product: call it at m and k, once for x and once for y
// (R3). Then x % m and y % m are both (the same number) % m.
// Checkpoint. Without either RemByProduct call: "Verification out of resource
// (ResidueTransfer)".
lemma ResidueTransfer(x: int, y: int, M: int, m: int)
  requires M > 0 && m > 0 && Divides(m, M) && x % M == y % M
  ensures x % m == y % m
{
  var k :| M == m * k;
  RemByProduct(x, m, k);
  RemByProduct(y, m, k);
}

/* SKELETON · CrtAll
  Prove the milestones above first, or your own versions of them.
  1. Two running values: x, the answer for the moduli used so far, and M, their product. Start
     from the empty prefix and loop with for i := 0 to |ms|.                                  R4
  2. Three invariants, one per role:
       M is the product of the prefix:        M == Prod(ms[..i])                              R4
       x is in range:                         0 <= x < M  (this also says M > 0)
       x solves the prefix: for every j < i, the j-th residue clause of the ensures.
  3. Crt2 merges x (modulo M) with rs[i] (modulo ms[i]), but it is a method: its certificate
     arguments must be compiled values, and the u, v inside Coprime are ghost. ProdCoprime says
     M and ms[i] are coprime; the GIVEN ExtGcd computes g and coefficients for them, and
     GcdIsOne says that g is 1. (A plain `var u, v :| …` also verifies: see Traps.)
  4. Call Crt2 with the certificate. Its result is the next x.
  5. The old residues survive: a forall statement over the earlier indices j, with an ensures,
     whose body calls FactorOfPrefix and then ResidueTransfer.                            R5, W1
  6. Before updating x and M: the extensionality step that unfolds Prod(ms[..i + 1]).         R4
  7. After the loop the invariants hold at i = |ms|: one more extensionality step makes
     ms[..|ms|] read as ms.                                                                   R4
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" three
  times, on the three parts of ensures 0 <= x < Prod(ms) && forall i :: …, and "out-parameter
  'x', which is subject to definite-assignment rules, might be uninitialized at this return
  point". Without the ProdCoprime call, the GcdIsOne call, either call inside the forall
  statement, the whole forall statement or the residue invariant: "Verification out of resource
  (CrtAll)". Without the step-6 assert: "this invariant could not be proved to be maintained by
  the loop", on M == Prod(ms[..i]). Without the step-7 assert: "a postcondition could not be
  proved on this return path", on ensures 0 <= x < Prod(ms) && …. Without 0 <= x < M: that
  postcondition error, and "result of operation might violate subset type constraint for 'nat'"
  at the ExtGcd call. With `ghost var u, v :| …` in place of step 3: "ghost variables such as u
  are allowed only in specification contexts" at the Crt2 call, before any verification.
*/

// BEGIN SPEC
method CrtAll(rs: seq<int>, ms: seq<int>) returns (x: int)
  requires |rs| == |ms| && (forall i :: 0 <= i < |ms| ==> ms[i] >= 2)
  requires forall i, j :: 0 <= i < j < |ms| ==> Coprime(ms[i], ms[j])
  ensures 0 <= x < Prod(ms) && forall i :: 0 <= i < |ms| ==> x % ms[i] == rs[i] % ms[i]
// END SPEC
{
  var M := 1;
  x := 0;
  for i := 0 to |ms|
    invariant M == Prod(ms[..i])
    invariant 0 <= x < M
    invariant forall j :: 0 <= j < i ==> x % ms[j] == rs[j] % ms[j]
  {
    ProdCoprime(ms[..i], ms[i]);
    // WHY: Crt2 is a method, so u and v must be compiled values; the ones inside Coprime are
    // ghost. ExtGcd computes a certificate for its g, and GcdIsOne shows that g is 1.
    var g, u, v := ExtGcd(M as nat, ms[i] as nat);
    GcdIsOne(M, ms[i], g);
    var x' := Crt2(x, rs[i], M, ms[i], u, v);
    forall j | 0 <= j < i ensures x' % ms[j] == rs[j] % ms[j] {
      FactorOfPrefix(ms, i, j);
      ResidueTransfer(x', x, M, ms[j]);
    }
    assert ms[..i + 1][..i] == ms[..i];
    x, M := x', M * ms[i];
  }
  assert ms[..|ms|] == ms;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One loop keeps x and the product M of the moduli used so far; each pass merges x (modulo M)
    with rs[i] (modulo ms[i]) by Crt2 (R4). Crt2 needs a compiled certificate for M and ms[i]:
    ProdCoprime says one exists, ExtGcd computes one for its g, GcdIsOne says g is 1. The old
    residues survive because each earlier modulus divides M (R5, W1).
H2. Invariants: M == Prod(ms[..i]), 0 <= x < M, and x solves every j < i. Milestones:
    CoprimeProduct is two `:|` lines and one witness assert (R1); ProdCoprime and FactorOfPrefix
    recurse on the shorter prefix (R2), FactorOfPrefix after assert ms[..i][..i - 1] == ms[..i - 1];
    GcdIsOne is DividesLinear(g, a, b, u, v) at the certificate; ResidueTransfer names
    var k :| M == m * k; and calls RemByProduct(x, m, k) and RemByProduct(y, m, k) (R3).
H3. CoprimeProduct: assert (a * b) * (u1 * u2) + c * (v1 + v2 - c * v1 * v2) == 1;
      (c * (v2 + v1 * b * u2) works as the second term too.)
    ProdCoprime: empty s: assert 1 * 1 + c * 0 == 1;  else ProdCoprime(s[..|s| - 1], c);
      CoprimeProduct(Prod(s[..|s| - 1]), s[|s| - 1], c);
    FactorOfPrefix: j == i - 1: assert Prod(ms[..i]) == ms[j] * Prod(ms[..i - 1]);  else
      FactorOfPrefix(ms, i - 1, j); var k :| Prod(ms[..i - 1]) == ms[j] * k;
      assert Prod(ms[..i]) == ms[j] * (k * ms[i - 1]);
    Loop body: ProdCoprime(ms[..i], ms[i]); var g, u, v := ExtGcd(M as nat, ms[i] as nat);
      GcdIsOne(M, ms[i], g); var x' := Crt2(x, rs[i], M, ms[i], u, v);
      forall j | 0 <= j < i ensures x' % ms[j] == rs[j] % ms[j] {
        FactorOfPrefix(ms, i, j); ResidueTransfer(x', x, M, ms[j]); }
      then R4's unfolding step and the update x, M := x', M * ms[i]; after the loop, R4's
      second extensionality step.
*/
