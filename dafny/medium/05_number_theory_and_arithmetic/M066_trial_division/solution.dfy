// M066 | Trial division up to sqrt(n) | 20 min | primality, cofactor argument, forall statement, nonlinear loop guard, GIVEN toolkit
// GOAL
//   Integers only. IsPrime(n), this topic's shared ghost predicate: n >= 2 and no d with
//   2 <= d < n has n % d == 0. Dafny's % is Euclidean (-7 / 3 == -3, -7 % 3 == 2, where C gives
//   -2 and -1); here n >= 0 and every divisor is >= 2, so it is the usual remainder. Prove
//   SqrtCutoff: to show n is prime it is enough to rule out the d with d * d <= n, because a
//   divisor k with k * k > n has a cofactor j = n / k (n == j * k) with j * j <= n. Then write
//   IsPrimeTD: try d = 2, 3, ... while d * d <= n, and answer true through SqrtCutoff. When
//   n >= 2 is not prime, IsPrimeTD also returns a witness w: a divisor (n % w == 0, w >= 2)
//   with w * w <= n. The mod toolkit is GIVEN below. The empty bodies fail with located errors
//   ("a postcondition could not be proved"); once SqrtCutoff's forall statement is in, expect
//   "out of resource", not a located error, for each missing fact.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the method below each have a SKELETON: the order in which those entries are used.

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

/* SKELETON · SqrtCutoff
  1. IsPrime(n) unfolds to n >= 2 and a forall over k. Prove the forall with a forall statement
     over every k with 2 <= k < n, ensuring n % k != 0. (A proof by contradiction also works:
     if !IsPrime(n), pick such a k with n % k == 0 using `:|`.)                                R1
  2. Inside, only one case needs work: n % k == 0 and k * k > n. A k with k * k <= n is ruled
     out by the requires, which the verifier uses at k because the goal mentions n % k. Put
     the case that needs work in an `if`; your job is to show it is impossible.               R1
  3. In that case name the cofactor j := n / k. With n % k == 0 the verifier knows n == j * k.
  4. Three facts about j, each from one MulLe call: j < k, j >= 2, and j * j <= n. For the
     first two, call MulLe inside an `if` on the case where the fact fails, so that the call's
     requires holds there and its ensures, read through n == j * k, contradicts a fact known
     there: k * k > n for the first, k < n for the second. The third needs no `if` once
     j < k is known. Other calls that give the same facts work too.                          R2
  5. The requires now applies at j and says n % j != 0, and the verifier knows n == j * k,
     but it cannot get n % j == 0 from that equation by itself. One GIVEN toolkit call can;
     more than one choice works.                                                              R3
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" on
  `ensures IsPrime(n)`. The forall statement of step 1 with an empty body: "possible violation
  of postcondition of forall statement". Any one call of step 4 or step 5 missing: "Verification
  out of resource (SqrtCutoff)".
*/

// BEGIN SPEC
ghost predicate IsPrime(n: int) { n >= 2 && forall d :: 2 <= d < n ==> n % d != 0 }

lemma SqrtCutoff(n: int)
  requires n >= 2 && forall d :: 2 <= d && d * d <= n ==> n % d != 0
  ensures IsPrime(n)
// END SPEC
{
  forall k | 2 <= k < n ensures n % k != 0 {
    if n % k == 0 && k * k > n {
      var j := n / k;
      if j >= k { MulLe(k, j, k); }
      if j < 2 { MulLe(j, 1, k); }
      MulLe(j, k, j);
      // WHY: the requires at j says n % j != 0, but n == j * k alone does not give the verifier
      // n % j == 0 (uniqueness of division); the toolkit call does, and the case closes.
      DivModUnique(n, j, k, 0);
    }
  }
}

/* SKELETON · IsPrimeTD
  1. n < 2 is not prime: return false. The witness ensures needs n >= 2, so any w will do.
  2. d := 2 and one loop `while d * d <= n`. Invariant: no e with 2 <= e < d has n % e == 0.
     Dafny guesses the loop's termination measure from the guard by itself.                  R4
  3. In the body: if n % d == 0, return false with d as the witness w (the guard gives
     d * d <= n, and the verifier sees d < n by itself); otherwise d := d + 1.               R4
  4. After the loop you know d * d > n and the invariant, but SqrtCutoff's requires speaks of
     every e with e * e <= n, and has no d in it. Bridge with a forall statement over those e,
     ensuring n % e != 0. The case e < d is the invariant; the case e >= d is impossible, and
     MulLe in that case shows it.                                                             R1, R2
  5. Call SqrtCutoff and return true (any w).
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" on
  `ensures b <==> IsPrime(n)` and on each conjunct of the witness ensures, and "out-parameter
  'w', which is subject to definite-assignment rules, might be uninitialized at this return
  point". Returning a w other than d at step 3: "a postcondition could not be proved on this
  return path" on the witness ensures. Without the invariant of step 2:
  "possible violation of postcondition of forall statement" on step 4's forall statement.
  Without the `return false` of step 3: "this invariant could not be proved to be maintained by
  the loop". Without the MulLe call of step 4, or without step 4's whole forall statement:
  "Verification out of resource (IsPrimeTD)". Without step 1: "a precondition for this call
  could not be proved" at the SqrtCutoff call. Without that call: "a postcondition could not be
  proved on this return path" on `ensures b <==> IsPrime(n)`.
*/

// BEGIN SPEC
method IsPrimeTD(n: nat) returns (b: bool, w: nat)
  ensures b <==> IsPrime(n)
  ensures !b && n >= 2 ==> 2 <= w && w * w <= n && n % w == 0
// END SPEC
{
  if n < 2 { return false, 0; }
  var d := 2;
  while d * d <= n
    invariant forall e :: 2 <= e < d ==> n % e != 0
  {
    if n % d == 0 { return false, d; }
    d := d + 1;
  }
  forall e | 2 <= e && e * e <= n ensures n % e != 0 {
    if e >= d { MulLe(d, e, d); }
  }
  SqrtCutoff(n);
  return true, 0;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. SqrtCutoff: a divisor k with k * k > n has a partner j = n / k with n == j * k, and j is a
    small divisor (2 <= j, j * j <= n), which the requires rules out. A forall statement over k
    with that case in an `if` (R1); each fact about j from one MulLe call in the branch where it
    fails (R2); the remainder of n by j from one toolkit call (R3). IsPrimeTD: a hit at d is
    the witness, since the guard says d * d <= n; the loop leaves "no divisor below d" and
    "d * d > n" (R4); turn them into SqrtCutoff's requires with a forall statement over e (R1)
    whose case e >= d MulLe rules out (R2).
H2. SqrtCutoff: forall k | 2 <= k < n ensures n % k != 0 { if n % k == 0 && k * k > n { ... } }.
    Inside: var j := n / k; j < k and j >= 2 each by MulLe in an `if` on the opposite case,
    j * j <= n by MulLe with no `if`, then DivModUnique at n, j and the quotient that
    n == j * k shows (R3). IsPrimeTD: invariant forall e :: 2 <= e < d ==> n % e != 0; in the
    body, a hit returns false with w = d; after the loop
    forall e | 2 <= e && e * e <= n ensures n % e != 0 { if e >= d { ... } }.
H3. if j >= k { MulLe(k, j, k); }  if j < 2 { MulLe(j, 1, k); }  MulLe(j, k, j);
    DivModUnique(n, j, k, 0);   (or: ModAddMul(0, k, j);)
    Loop: if n % d == 0 { return false, d; }  Bridge: if e >= d { MulLe(d, e, d); }
    (d * d <= e * d; the verifier closes the case from there.) Then SqrtCutoff(n); return true, 0;
    These are one choice of calls; others that give the same facts work as well.
*/
