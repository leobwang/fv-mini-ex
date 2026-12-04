// H036 | Montgomery reduction (REDC) | 60-120 min | Montgomery reduction, exact division, conditional subtraction, lemma call before an assignment, method call precondition, certificate from a remainder, helper lemmas
// GOAL
//   Integers only (int). Montgomery reduction (REDC, Montgomery 1985), the step inside the modular
//   multipliers of RSA (Rivest-Shamir-Adleman public-key encryption) and ECC (elliptic-curve
//   cryptography). N > 0 is the modulus and R > 0 the radix (in hardware R = 2^k, so % R and / R
//   are a mask and a shift). Np ("N prime") is chosen so that N * Np leaves R - 1 mod R, i.e.
//   N * Np is -1 mod R, written (N * Np) % R == R - 1. REDC, for 0 <= T < N * R:
//   m := ((T % R) * Np) % R, then u := (T + m * N) / R (an exact division), then t := u, minus N
//   once if u >= N. Redc's spec: t is u or u - N, t is in 0 .. N - 1, and (t * R) % N == T % N
//   (t is T divided by R, mod N). The Montgomery form of x is x * R mod N. MontMul(a, b), for a, b
//   in 0 .. N - 1, returns c in 0 .. N - 1 with (c * R) % N == (a * b) % N: c is a * b divided by
//   R, mod N, NOT a * b mod N. So when a and b are Montgomery forms, c is the Montgomery form of
//   their product. RCancel: the map x -> x * R mod N is one-to-one on 0 .. N - 1 (the Montgomery
//   form loses nothing). Divides(d, n) says n == d * k for some integer k (an exists, not %).
//   % and / are Dafny's Euclidean ones (-7 / 3 == -3, -7 % 3 == 2; C gives -2 and -1); every
//   divisor here is positive. The GIVEN lemmas are already proved. Expect "out of resource" as
//   the first error: it does not mean the statement is false.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Redc, MontMul and RCancel each have a SKELETON: the order in which those entries are used.
//   Each MILESTONE has its own short plan.

// BEGIN SPEC
ghost predicate Divides(d: int, n: int) { exists k :: n == d * k }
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

// GIVEN (proved in crt_uniqueness)
// The certificate m * u + n * v == 1 says m and n are coprime; then m | n * k gives m | k.
lemma EuclidLemma(m: int, n: int, u: int, v: int, k: int)
  requires m * u + n * v == 1 && Divides(m, n * k)
  ensures Divides(m, k)
{
  var l :| n * k == m * l;
  assert k == k * (m * u + n * v);
  assert k == m * (k * u + l * v);
}

// MILESTONE (optional: change or delete)
// T + m * N is a multiple of R, stated as a remainder (m as in Redc).
// Plan: name the quotients by R of T, of (T % R) * Np and of N * Np; the verifier knows each
// number is its quotient times R plus its remainder. Multiply out T + m * N on paper with those
// three equations (the requires gives the last remainder) and collect it as w * R. Then
// DivModUnique with remainder 0 (R1, R6). With the right w the call alone verifies; an assert of
// the equation T + m * N == w * R before it is optional, a way to test w.
// Checkpoints. Empty body: "Verification out of resource (RedcDivisible)". A wrong w with the
// assert: usually "assertion might not hold" on it, but some wrong w (one off by 1, say) give
// out of resource instead. A wrong w and no assert: "a precondition for this call could not be
// proved" at the DivModUnique call, or out of resource. The assert without the call: out of
// resource.
lemma RedcDivisible(T: int, N: int, R: int, Np: int)
  requires R > 0 && (N * Np) % R == R - 1
  ensures (T + (((T % R) * Np) % R) * N) % R == 0
{
  var r, m := T % R, ((T % R) * Np) % R;
  var w := T / R + r * ((N * Np) / R + 1) - ((r * Np) / R) * N;
  assert T + m * N == w * R;   // optional: tests w; the call alone verifies with this w
  DivModUnique(T + m * N, R, w, 0);
}

// MILESTONE (optional: change or delete)
// Before the conditional subtraction, t is below 2 * N.
// Plan: T < N * R, and m * N is at most R * N: one nonlinear fact, one MulLe call (R4). The
// verifier divides the sum by R by itself.
// Checkpoint. Empty body: "Verification out of resource (RedcBound)".
lemma RedcBound(T: int, N: int, R: int, m: int)
  requires N > 0 && R > 0 && 0 <= T < N * R && 0 <= m < R && (T + m * N) % R == 0
  ensures 0 <= (T + m * N) / R < 2 * N
{
  MulLe(m, R, N);
}

// MILESTONE (optional: change or delete)
// Subtracting N from t keeps t * R mod N.
// Plan: (t - N) * R is t * R plus a multiple of N; one ModAddMul call.
// Checkpoint. Empty body: "Verification out of resource (ShiftCong)".
lemma ShiftCong(t: int, R: int, N: int)
  requires N > 0
  ensures ((t - N) * R) % N == (t * R) % N
{
  ModAddMul(t * R, -R, N);
}

/* SKELETON · Redc
  Prove the three milestones above first, or your own versions of them.
  1. m as in the GOAL, then RedcDivisible: T + m * N is a multiple of R, as a remainder.       R1
  2. t := (T + m * N) / R. With step 1 the division is exact, and the verifier proves
     t * R == T + m * N by itself, but only as an assert you write: in this method's busy
     context it does not find it unasked.                                                    R2
  3. RedcBound: t is in 0 .. 2 * N - 1 (before or after step 2: both work).                   R4
  4. t * R is T plus a multiple of N, so (t * R) % N == T % N: one GIVEN ModAddMul call.   GIVEN
  5. If t >= N, subtract N once. ShiftCong keeps the step-4 fact; it is about the value BEFORE
     the subtraction, so call it before the assignment, while t still names that value.      R3
  Checkpoints. Every missing step gives the same error, "Verification out of resource (Redc)":
  the method is verified as one unit, so the verifier cannot say which fact it lacks. Without
  step 1, 3 or 4, without the step-2 assert, without the ShiftCong call, or with ShiftCong
  called after the subtraction at t: that error each time. So add the steps in order. The
  second ensures (t is (T + m * N) / R or that minus N) needs no step of its own: REDC's code
  gives it.
*/

// BEGIN SPEC
method Redc(T: int, N: int, R: int, Np: int) returns (t: int)
  requires N > 0 && R > 0 && 0 <= T < N * R && (N * Np) % R == R - 1
  ensures 0 <= t < N && (t * R) % N == T % N
  ensures var u := (T + (((T % R) * Np) % R) * N) / R; t == u || t == u - N
// END SPEC
{
  var m := ((T % R) * Np) % R;
  RedcDivisible(T, N, R, Np);
  t := (T + m * N) / R;
  // WHY: true by the remainder 0 of RedcDivisible, and proved by itself, but only when asked:
  // without this line the busy method runs out of resource.
  assert t * R == T + m * N;
  RedcBound(T, N, R, m);
  ModAddMul(T, m, N);
  if t >= N {
    ShiftCong(t, R, N);
    t := t - N;
  }
}

// MILESTONE (optional: change or delete)
// The product of two numbers in 0 .. N - 1 fits below N * R, as Redc requires.
// Plan: one MulLe call suffices, and more than one choice of call works (R4). The verifier
// finishes the strict bound by itself. More calls are not safer: an extra MulLe fact can push
// the verifier out of resource.
// Checkpoint. Empty body: "Verification out of resource (ProductFits)".
lemma ProductFits(a: int, b: int, N: int, R: int)
  requires 0 < N < R && 0 <= a < N && 0 <= b < N
  ensures 0 <= a * b < N * R
{
  MulLe(b, R, a);
}

/* SKELETON · MontMul
  1. ProductFits, so that Redc's requires holds at T = a * b.                                R5
  2. One Redc call at a * b. Its ensures at that argument are exactly MontMul's.              R5
  Checkpoint. Without step 1: "Verification out of resource (MontMul)", not a precondition
  error: the verifier gives up looking for the nonlinear bound.
*/

// BEGIN SPEC
method MontMul(a: int, b: int, N: int, R: int, Np: int) returns (c: int)
  requires 0 < N < R && 0 <= a < N && 0 <= b < N && (N * Np) % R == R - 1
  ensures 0 <= c < N && (c * R) % N == (a * b) % N
// END SPEC
{
  ProductFits(a, b, N, R);
  c := Redc(a * b, N, R, Np);
}

/* SKELETON · RCancel
  1. N divides R * (x - y): x * R and y * R have the same remainder, so their difference is N
     times the difference of their quotients. Write that witness as an assert.               R6
  2. A certificate N * u + R * v == 1 from the requires (N * Np) % R == R - 1: the verifier
     knows N * Np is its quotient by R times R, plus R - 1, so that quotient is a term you may
     use. Find u and v on paper, then call EuclidLemma with them at k = x - y.               R6
  3. Nothing more: x - y is a multiple of N strictly between -N and N, and the verifier
     concludes x == y by itself (N is one factor here).                                       R6
  Checkpoints. Empty body: "Verification out of resource (RCancel)". Without step 1, with a
  wrong witness in step 1, or with a wrong u or v: the same. To test a certificate on its own,
  assert it as the only line of the body: a wrong one gives "assertion might not hold" on it.
*/

// BEGIN SPEC
lemma RCancel(x: int, y: int, N: int, R: int, Np: int)
  requires N > 0 && R > 0 && (N * Np) % R == R - 1 && 0 <= x < N && 0 <= y < N && (x * R) % N == (y * R) % N
  ensures x == y
// END SPEC
{
  assert R * (x - y) == N * ((x * R) / N - (y * R) / N);
  EuclidLemma(N, R, -Np, (N * Np) / R + 1, x - y);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Redc is five facts in a row: T + m * N is a multiple of R (R1), so the division is exact
    (R2); t < 2 * N (R4); t * R is T plus a multiple of N (ModAddMul); one subtraction keeps
    that (R3). MontMul is one Redc call once a * b < N * R is known (R5). RCancel: N divides
    R * (x - y), and a certificate from Np makes N and R coprime, so EuclidLemma (R6).
H2. RedcDivisible: with r := T % R, w is T / R + r * (q + 1) - ((r * Np) / R) * N, where
    q := (N * Np) / R; then DivModUnique(T + m * N, R, w, 0). RedcBound: MulLe(m, R, N).
    ShiftCong: ModAddMul(t * R, -R, N). ProductFits: MulLe(b, R, a) (or MulLe(a, N, b)).
    RCancel: the witness (x * R) / N - (y * R) / N; the certificate u = -Np,
    v = (N * Np) / R + 1.
H3. Redc:     var m := ((T % R) * Np) % R;
              RedcDivisible(T, N, R, Np);
              t := (T + m * N) / R;
              assert t * R == T + m * N;
              RedcBound(T, N, R, m);
              ModAddMul(T, m, N);
              if t >= N { ShiftCong(t, R, N); t := t - N; }
    MontMul:  ProductFits(a, b, N, R); c := Redc(a * b, N, R, Np);
    RCancel:  assert R * (x - y) == N * ((x * R) / N - (y * R) / N);
              EuclidLemma(N, R, -Np, (N * Np) / R + 1, x - y);
*/
