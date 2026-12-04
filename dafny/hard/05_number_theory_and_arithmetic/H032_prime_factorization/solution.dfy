// H032 | Prime factorization by trial division | 45-90 min | trial division, lexicographic decreases, quantified loop invariants, forall statement, trigger term, GIVEN lemmas, milestones
// GOAL
//   Integers only. Factor n >= 1 into primes: return fs with Product(fs) == n, every element
//   prime, in ascending order (for n == 1, fs is empty). IsPrime(p), this topic's shared ghost
//   predicate: p >= 2 and no d with 2 <= d < p has p % d == 0. Product(s), also shared, multiplies
//   the elements of s, peeling off the LAST one; Product([]) == 1. % is Dafny's Euclidean
//   remainder: for a divisor b > 0, x % b lies in 0 .. b - 1 even for negative x (-7 / 3 == -3,
//   -7 % 3 == 2, where C gives -2 and -1); every divisor here is >= 2. The suggested algorithm is
//   trial division: keep the unfactored part m and a candidate d; divide d out of m while it
//   divides m, otherwise try d + 1. MulLe and DivModUnique are GIVEN below, already proved.
//   Expect "out of resource" as the first error: it does not mean the statement is false.
//
// GUIDE
//   Entries R1–R5 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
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

// MILESTONE (optional: change or delete)
// If b leaves remainder 0 in a, and c leaves remainder 0 in b, then c leaves remainder 0 in a.
lemma ZeroRemTrans(a: int, b: int, c: int)
  requires b > 0 && c > 0 && a % b == 0 && b % c == 0
  ensures a % c == 0
{
  DivModUnique(a, c, (a / b) * (b / c), 0);
}

// MILESTONE (optional: change or delete)
// The smallest d >= 2 that leaves remainder 0 in m is prime.
lemma SmallestIsPrime(m: int, d: int)
  requires d >= 2 && m > 0 && m % d == 0 && forall k :: 2 <= k < d ==> m % k != 0
  ensures IsPrime(d)
{
  forall k | 2 <= k < d ensures d % k != 0 {
    if d % k == 0 { ZeroRemTrans(m, d, k); }
  }
}

// MILESTONE (optional: change or delete)
// What leaves remainder 0 in the quotient m / d leaves remainder 0 in m.
lemma QuotientKeeps(m: int, d: int, e: int)
  requires d >= 2 && m > 0 && m % d == 0 && e >= 2 && (m / d) % e == 0
  ensures m % e == 0
{
  DivModUnique(m, m / d, d, 0);
  ZeroRemTrans(m, m / d, e);
}

// Helper of your own (step 4 of the SKELETON): dividing d out of m and appending d to fs keeps
// the product, and m / d is smaller than m.
lemma DivideOut(fs: seq<nat>, m: int, d: int)
  requires d >= 2 && m > 0 && m % d == 0
  ensures Product(fs + [d]) * (m / d) == Product(fs) * m
  ensures m / d < m
{
  MulLe(2, d, m / d);
}

/* SKELETON · Factor
  1. Three variables: fs (start empty), the unfactored part m (start n) and the candidate d
     (start 2). Declare m and d as int, not nat (Traps). One loop: while m > 1.
  2. Invariants, by role (m >= 1 and d >= 2 the verifier finds by itself):
       nothing is lost:                 Product(fs) times m is n
       fs is right so far:              every element is prime, and fs is sorted
       fs never passes the candidate:   every element of fs is at most d                  R5
       no small divisor is left in m:   forall k :: 2 <= k < d ==> m % k …                R2
  3. A decreases clause with two components. Dividing d out makes m smaller; stepping d
     leaves m alone, so the other component must shrink then. A component that goes down
     must be >= 0 before the step (its value after may be negative).                      R1
  4. Branch "d divides m": name q := m / d. Three facts:
       d is prime: milestone SmallestIsPrime.
       no k in 2 .. d - 1 divides q: a forall statement over k. In the case where k would
       divide q, milestone QuotientKeeps contradicts the invariant for m.              R4, W1
       the product after appending d, and q < m: nonlinear facts. Write one helper lemma
       of your own above this SKELETON, on bare fs, m and d, that ensures both, and call it
       here. Its body: one call of the GIVEN MulLe, for q < m (division_is_unique). An empty
       body verified too, but used a third of the resource limit.
       Proved inline in Factor instead, they make Factor run out of resource in most
       orders of the invariants (Traps).
     Then append d to fs and set m to q.
  5. Branch "d does not divide m": step d. The decreases component with d in it goes down,
     so it must be >= 0 before the step: here d <= m. The "no small divisor" invariant
     applied at k = m gives it, once the term that invariant matches on is in the proof.  R2
  6. Milestones (optional). ZeroRemTrans: one call of DivModUnique with remainder 0, at a
     multiplier that writes a as a multiple of c.                                         R3
     SmallestIsPrime: a forall statement over k, with a case split as in step 4.      R4, W1
     QuotientKeeps: DivModUnique and ZeroRemTrans, or one DivModUnique call.              R3
  Checkpoints. Measured on a solution of this shape, in every order of the step 2 invariants
  (with and without m >= 1 and d >= 2 written out). Where the order changes the message, the
  usual one comes first. No decreases clause: "cannot prove termination; try supplying a
  decreases clause for the loop" at the while; `decreases m` alone: "decreases expression might
  not decrease" there. Without the step 5 term: "decreases expression at index 1 must be bounded
  below by 0 at end of loop iteration". Without the "at most d" invariant: "this invariant could
  not be proved to be maintained by the loop" on the sorted invariant, or "Verification out of
  resource (Factor)". Without the SmallestIsPrime call: the same message on the "every element
  is prime" invariant, or out of resource. Without the forall statement of step 4: the same
  message on the "no small divisor" invariant, or out of resource. Without the helper call of
  step 4: "Verification out of resource (Factor)" in almost every order (3 of the 240 verified
  anyway). The QuotientKeeps call outside the case split: "a precondition for this call could
  not be proved". m and d declared by `var m, d := n, 2;`: "result of operation might violate
  subset type constraint for 'nat'" on the decreases clause. In a few orders the verifier
  instead stops with "Verification of 'Factor' timed out after 30 seconds", once even with every
  step present: reorder the invariants (Traps). Empty milestone bodies: "Verification out of
  resource (ZeroRemTrans)", the same for QuotientKeeps, and for SmallestIsPrime "a postcondition
  could not be proved on this return path" on `ensures IsPrime(d)`; with its forall statement
  written but no call in the bad case, "possible violation of postcondition of forall statement"
  there, as in W1's off row.
*/

// BEGIN SPEC
ghost predicate IsPrime(n: int) { n >= 2 && forall d :: 2 <= d < n ==> n % d != 0 }

function Product(s: seq<nat>): nat { if |s| == 0 then 1 else Product(s[..|s|-1]) * s[|s|-1] }

method Factor(n: nat) returns (fs: seq<nat>)
  requires n >= 1
  ensures Product(fs) == n
  ensures forall i :: 0 <= i < |fs| ==> IsPrime(fs[i])
  ensures forall i, j :: 0 <= i < j < |fs| ==> fs[i] <= fs[j]
// END SPEC
{
  fs := [];
  var m: int, d: int := n, 2;
  while m > 1
    invariant Product(fs) * m == n
    invariant forall i :: 0 <= i < |fs| ==> IsPrime(fs[i])
    invariant forall i :: 0 <= i < |fs| ==> fs[i] <= d
    invariant forall i, j :: 0 <= i < j < |fs| ==> fs[i] <= fs[j]
    invariant forall k :: 2 <= k < d ==> m % k != 0
    decreases m, m - d
  {
    if m % d == 0 {
      var q := m / d;
      SmallestIsPrime(m, d);
      forall e | 2 <= e < d ensures q % e != 0 {
        if q % e == 0 { QuotientKeeps(m, d, e); }
      }
      DivideOut(fs, m, d);
      fs, m := fs + [d], q;
    } else {
      // WHY: the invariant "no k in 2 .. d - 1 divides m" is used only at terms m % _ in the
      // proof. Naming m % m puts k = m in play: m % m == 0, so m >= d, and m - d is >= 0
      // before the step, which the decreases clause needs.
      assert m % m == 0;
      d := d + 1;
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Trial division with m (left to factor) and d (the candidate). The loop needs invariants
    that tie fs, m and d together (R5, R2) and a two-part decreases clause (R1). Every
    remainder-0 fact goes through DivModUnique with remainder 0 (R3), and the facts "for every
    k below d" through a forall statement whose bad case is contradictory (R4, W1).
H2. Invariants: Product(fs) * m == n; every element of fs is prime and at most d; fs sorted; no
    k in 2 .. d - 1 divides m. decreases m, m - d (m - d, m works too). In the else branch,
    assert the value of m % m (R2). The divide branch: a helper DivideOut(fs, m, d) ensuring
    Product(fs + [d]) * (m / d) == Product(fs) * m and m / d < m, proved by one MulLe call.
    ZeroRemTrans: write a as (multiplier) * c; the verifier checks that equation by itself, so
    one DivModUnique call finishes (R3). SmallestIsPrime: forall k, and if d % k == 0 call
    ZeroRemTrans (W1). QuotientKeeps: DivModUnique for m % (m / d), then ZeroRemTrans.
H3. invariant forall i :: 0 <= i < |fs| ==> fs[i] <= d
    invariant forall k :: 2 <= k < d ==> m % k != 0      decreases m, m - d
    if m % d == 0 { var q := m / d; SmallestIsPrime(m, d);
      forall e | 2 <= e < d ensures q % e != 0 { if q % e == 0 { QuotientKeeps(m, d, e); } }
      DivideOut(fs, m, d); fs, m := fs + [d], q; }
    else { assert m % m == 0; d := d + 1; }
    DivideOut: MulLe(2, d, m / d);
    ZeroRemTrans: DivModUnique(a, c, (a / b) * (b / c), 0);
    QuotientKeeps: DivModUnique(m, m / d, d, 0); ZeroRemTrans(m, m / d, e);
      (or the single call DivModUnique(m, e, d * ((m / d) / e), 0);)
*/
