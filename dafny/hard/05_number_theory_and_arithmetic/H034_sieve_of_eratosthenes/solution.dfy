// H034 | Sieve of Eratosthenes | 60-90 min | frozen algorithm, invariant predicate, induction following a recursion, sequence update, :| witness, GIVEN lemmas, milestones
// GOAL
//   Integers only (int/nat). IsPrime(n), this topic's shared ghost predicate: n >= 2 and no d
//   with 2 <= d < n has n % d == 0. % is Dafny's Euclidean remainder: for a divisor m > 0 it
//   lies in 0 .. m - 1 even for negative x (-7 / 3 == -3, -7 % 3 == 2, where C gives -2 and -1);
//   every divisor here is >= 1. The sieve is FROZEN in the spec as three compiled functions over
//   marks: seq<bool>, where marks[k] means "k is still a candidate". Cross(marks, p, j) sets
//   marks[j], marks[j + p], marks[j + 2p], ... to false. SieveFrom(marks, p): while p * p <
//   |marks|, if marks[p] is still true, cross out from p * p on in steps of p; then go on with
//   p + 1. Sieve(n) starts from "every k >= 2 is a candidate" over 0 .. n, at p = 2. Prove
//   SieveCorrect: Sieve(n)[k] is true exactly for the primes k <= n. (The algorithm is frozen
//   because a spec about the result alone would also accept trial division of every k.)
//   SieveCorrect and the recursive milestones carry {:induction false}: automatic induction is
//   off, so each induction hypothesis is a recursive call you write. The mod toolkit and
//   SqrtCutoff are GIVEN below the spec, already proved. The empty bodies fail with located
//   errors ("a postcondition could not be proved"), except ZeroRemTrans, which runs out of
//   resource. Once a step is in, a missing remainder or nonlinear fact usually shows as
//   "Verification out of resource (L)", not as a located error: it does not mean the statement
//   is false.
//
// GUIDE
//   Entries R1–R6 and W1 (R1 + a forall statement): one per construct, each an experiment
//   (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used. Each MILESTONE
//   has its own short plan.

// BEGIN SPEC
ghost predicate IsPrime(n: int) { n >= 2 && forall d :: 2 <= d < n ==> n % d != 0 }

function Cross(marks: seq<bool>, p: nat, j: nat): (r: seq<bool>)
  requires p >= 1
  ensures |r| == |marks|
  decreases |marks| - j
{
  if j >= |marks| then marks else Cross(marks[j := false], p, j + p)
}

function SieveFrom(marks: seq<bool>, p: nat): (r: seq<bool>)
  requires p >= 2
  ensures |r| == |marks|
  decreases |marks| - p
{
  if p * p >= |marks| then marks
  else SieveFrom(if marks[p] then Cross(marks, p, p * p) else marks, p + 1)
}

function Sieve(n: nat): (r: seq<bool>)
  ensures |r| == n + 1
{
  SieveFrom(seq(n + 1, k => k >= 2), 2)
}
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

// GIVEN (proved in trial_division)
// To show n is prime it is enough to rule out the divisors d with d * d <= n.
lemma SqrtCutoff(n: int)
  requires n >= 2 && forall d :: 2 <= d && d * d <= n ==> n % d != 0
  ensures IsPrime(n)
{
  forall k | 2 <= k < n ensures n % k != 0 {
    if n % k == 0 && k * k > n {
      var j := n / k;
      if j >= k { MulLe(k, j, k); }
      if j < 2 { MulLe(j, 1, k); }
      MulLe(j, k, j);
      DivModUnique(n, j, k, 0);
    }
  }
}

// MILESTONE (optional: change or delete)
// What Cross does at one position k: it clears k exactly when k is j plus a multiple of p.
// Plan: follow Cross's recursion (R1). When j < |marks|, the induction hypothesis is CrossSpec
// at Cross's own recursive arguments and the same k. For a k at or past j + p, the hypothesis
// speaks of the remainder of k - (j + p), the goal of the remainder of k - j: one toolkit call
// (R2). A k between j and j + p needs no step.
// Keep {:induction false}: it is part of the exercise. Without it Dafny makes the recursive
// call for you, the lemma verifies with that call deleted, and R1 is never practiced.
// Checkpoints. Without the recursive call: "a postcondition could not be proved on this return
// path", on the ensures. Without the toolkit call: "Verification out of resource (CrossSpec)".
lemma {:induction false} CrossSpec(marks: seq<bool>, p: nat, j: nat, k: nat)
  requires p >= 1 && k < |marks|
  ensures Cross(marks, p, j)[k] == (marks[k] && !(k >= j && (k - j) % p == 0))
  decreases |marks| - j
{
  if j < |marks| {
    CrossSpec(marks[j := false], p, j + p, k);
    if k >= j + p {
      ModAddMul(k - j - p, 1, p);
    }
  }
}

// MILESTONE (optional: change or delete)
// The invariant: what the marks say when SieveFrom reaches p, i.e. after every p' < p is done.
// Plan: marks[k] is true exactly when k >= 2 and no d that is already sieved divides k, where
// the d counted are those with 2 <= d < p and one more condition that comes from Cross
// starting at p * p, not at 2 * p (cheatsheet Traps). The start mask of Sieve(n) must satisfy
// Inv(_, 2) with no step (R3). Checkpoints: see the SKELETON below.
ghost predicate Inv(marks: seq<bool>, p: nat)
{
  // WHY: p clears its multiples only from p * p on, so a d counts against k only once
  // d * d <= k. Without that condition the invariant is false: a prime p is a multiple of
  // itself, yet marks[p] stays true.
  forall k :: 0 <= k < |marks| ==>
    (marks[k] <==> k >= 2 && forall d :: 2 <= d < p && d * d <= k ==> k % d != 0)
}

// MILESTONE (optional: change or delete)
// If b divides a and c divides b (remainder 0 both times), then c divides a.
// Plan: one DivModUnique call with remainder 0, at a quotient that writes a as a multiple of c
// (R4). The verifier checks that equation by itself, but never picks the quotient.
// Checkpoint. Empty body: "Verification out of resource (ZeroRemTrans)".
lemma ZeroRemTrans(a: int, b: int, c: int)
  requires b > 0 && c > 0 && a % b == 0 && b % c == 0
  ensures a % c == 0
{
  DivModUnique(a, c, (a / b) * (b / c), 0);
}

// MILESTONE (optional: change or delete)
// One pass of SieveFrom keeps Inv, from p to p + 1.
// Plan: case split on marks[p].
//   marks[p] true: a forall statement over every position k, calling CrossSpec at k (W1). For a
//   k at or past p * p, one toolkit call relates (k - p * p) % p to k % p (R2).
//   marks[p] false: Inv at position p gives a d below p that divides p. Name it with :| (R5).
//   The new condition of Inv(_, p + 1) is about p itself, and a k that p divides is a k that
//   the named d divides: a forall statement over those k, each with one ZeroRemTrans call. It
//   also needs the nonlinear fact p <= p * p: one MulLe call before the forall.
// Checkpoints. Without the CrossSpec call: "possible violation of postcondition of forall
// statement". Without the toolkit call, or without the ZeroRemTrans call: "Verification out of
// resource (StepInv)". Without the :| line: "unresolved identifier: d". Without the MulLe call
// StepInv still passes ./check, whose learner limit is 10M resource units per lemma
// (--resource-limit 10000000), but it costs about 6M instead of about 0.1M and fails the strict
// 5M limit the reference solution is held to. Keep the call.
lemma StepInv(marks: seq<bool>, p: nat)
  requires p >= 2 && p * p < |marks| && Inv(marks, p)
  ensures Inv(if marks[p] then Cross(marks, p, p * p) else marks, p + 1)
{
  if marks[p] {
    var next := Cross(marks, p, p * p);
    forall k | 0 <= k < |marks|
      ensures next[k] <==> k >= 2 && forall d :: 2 <= d < p + 1 && d * d <= k ==> k % d != 0
    {
      CrossSpec(marks, p, p * p, k);
      if k >= p * p { ModAddMul(k - p * p, p, p); }
    }
  } else {
    var d :| 2 <= d < p && d * d <= p && p % d == 0;
    MulLe(1, p, p);
    forall k | 0 <= k < |marks| && p * p <= k && k % p == 0 ensures k % d == 0 {
      ZeroRemTrans(k, p, d);
    }
  }
}

// MILESTONE (optional: change or delete)
// From any marks that satisfy Inv(_, p), SieveFrom finishes with exactly the primes.
// Plan: follow SieveFrom's recursion (R3). While p * p < |marks|: StepInv, then FromInv at
// SieveFrom's recursive arguments. At the stop (p * p >= |marks|) the marks are returned as
// they are: for a marked k, every d with d * d <= k is below p (rule out the other case with one
// MulLe call, R6), so SqrtCutoff applies. An unmarked k >= 2 has a divisor, and the verifier
// sees by itself that it is not prime.
// Keep {:induction false}, as in CrossSpec: without it the lemma verifies with the recursive
// call deleted, and R3 is never practiced.
// Checkpoints. Without the MulLe call: "Verification out of resource (FromInv)". Without the
// SqrtCutoff call: "possible violation of postcondition of forall statement". Without StepInv:
// "a precondition for this call could not be proved" at the recursive call, on Inv(marks, p).
// Without the recursive call: "Verification out of resource (FromInv)".
lemma {:induction false} FromInv(marks: seq<bool>, p: nat)
  requires p >= 2 && Inv(marks, p)
  ensures forall k :: 0 <= k < |marks| ==> (SieveFrom(marks, p)[k] <==> IsPrime(k))
  decreases |marks| - p
{
  if p * p >= |marks| {
    forall k | 0 <= k < |marks| ensures marks[k] <==> IsPrime(k) {
      if marks[k] {
        forall d | 2 <= d && d * d <= k ensures k % d != 0 {
          if d >= p { MulLe(p, d, p); }
        }
        SqrtCutoff(k);
      }
    }
  } else {
    StepInv(marks, p);
    FromInv(if marks[p] then Cross(marks, p, p * p) else marks, p + 1);
  }
}

/* SKELETON · SieveCorrect
  Prove the five milestones above first, or your own versions of them. They form a chain:
  1. CrossSpec: what Cross does at one position, by an induction that follows Cross.       R1, R2
  2. Inv: the state of the marks when SieveFrom reaches p. Its role: "marked" means "k >= 2 and
     no sieved d divides k". The sieved d are below p, and a d counts against k only once
     Cross could have reached k. The start mask must satisfy Inv(_, 2) with no step.          R3
  3. ZeroRemTrans: divisibility (remainder 0) passes from b to a divisor c of b.              R4
  4. StepInv: one pass keeps Inv. Two cases: one uses CrossSpec at every position, the other
     names a divisor of p and moves divisibility from p to it.                 W1, R2, R5, R6
  5. FromInv: an induction that follows SieveFrom; StepInv supplies the requires of the next
     call. At the stop, bridge Inv to SqrtCutoff's requires.                             R3, R6
  6. SieveCorrect itself: one call of FromInv, on the start mask of Sieve(n).                R3
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", with
  `ensures forall k :: 0 <= k <= n ==> (Sieve(n)[k] <==> IsPrime(k))` as related location.
  With Inv missing the condition of step 2 that ties d to k (only 2 <= d < p): StepInv fails
  with "a postcondition could not be proved on this return path" on its ensures, and FromInv
  with "possible violation of postcondition of forall statement". With Inv still `true` and the
  other milestones proved: five errors, among them "cannot establish the existence of LHS values
  that satisfy the such-that predicate" at StepInv's :| line.
*/

// BEGIN SPEC
lemma {:induction false} SieveCorrect(n: nat)
  ensures forall k :: 0 <= k <= n ==> (Sieve(n)[k] <==> IsPrime(k))
// END SPEC
{
  FromInv(seq(n + 1, k => k >= 2), 2);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each recursive function gets a lemma that recurses the same way: CrossSpec follows Cross
    (R1), FromInv follows SieveFrom (R3). FromInv needs a requires that holds at every p the
    recursion reaches, and that requires is Inv. Remainders shift with ModAddMul (R2), a
    divisor is named with :| (R5), divisibility passes on through DivModUnique with remainder 0
    (R4), and nonlinear facts come from MulLe (R6).
H2. Inv(marks, p) speaks of every position k: marks[k] exactly when k >= 2 and no counted d
    has k % d == 0. A d counts when 2 <= d < p and, since Cross for d starts at d * d, only
    when d * d <= k. CrossSpec: when j < |marks|, recurse on marks[j := false] and
    j + p; for k >= j + p, ModAddMul relates (k - j - p) % p to (k - j) % p. StepInv, marks[p]
    case: a forall statement over k with CrossSpec at k, and ModAddMul for k >= p * p. Other
    case: var d :| ...; MulLe for p <= p * p; then a forall statement over the k with
    p * p <= k and k % p == 0 that ensures k % d == 0. FromInv at the stop: a forall statement
    over d with d * d <= k, where the case d >= p is ruled out by MulLe, then SqrtCutoff(k).
H3. Inv:  forall k :: 0 <= k < |marks| ==>
              (marks[k] <==> k >= 2 && forall d :: 2 <= d < p && d * d <= k ==> k % d != 0)
    CrossSpec:  if j < |marks| { CrossSpec(marks[j := false], p, j + p, k);
                                 if k >= j + p { ModAddMul(k - j - p, 1, p); } }
    ZeroRemTrans:  DivModUnique(a, c, (a / b) * (b / c), 0);
    StepInv:  if marks[p] { forall k | 0 <= k < |marks| ensures (Inv's body at p + 1, for k)
                { CrossSpec(marks, p, p * p, k); if k >= p * p { ModAddMul(k - p * p, p, p); } } }
      else { var d :| 2 <= d < p && d * d <= p && p % d == 0;  MulLe(1, p, p);
             forall k | 0 <= k < |marks| && p * p <= k && k % p == 0 ensures k % d == 0
               { ZeroRemTrans(k, p, d); } }
    FromInv:  if p * p >= |marks| { forall k | 0 <= k < |marks| ensures marks[k] <==> IsPrime(k)
        { if marks[k] { forall d | 2 <= d && d * d <= k ensures k % d != 0
                          { if d >= p { MulLe(p, d, p); } }
                        SqrtCutoff(k); } } }
      else { StepInv(marks, p);
             FromInv(if marks[p] then Cross(marks, p, p * p) else marks, p + 1); }
    SieveCorrect:  FromInv(seq(n + 1, k => k >= 2), 2);
    These are one choice of calls. Others work too: in CrossSpec, ModAddMul(k - j, -1, p)
    followed by the regrouping assert (k - j) + (-1) * p == k - j - p; (without the assert it
    runs out of resource). In FromInv, MulLe(p, d, d) alone runs out of resource; together
    with MulLe(p, d, p) it verifies.
*/
