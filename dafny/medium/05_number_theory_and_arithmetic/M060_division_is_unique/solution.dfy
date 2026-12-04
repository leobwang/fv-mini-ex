// M060 | Euclidean division is unique (mod toolkit) | 15-20 min | Euclidean / and %, uniqueness, nonlinear helper lemma, case split
// GOAL
//   Dafny's / and % are Euclidean: for m > 0, x == (x / m) * m + x % m with 0 <= x % m < m, also
//   for negative x. Prove that x / m and x % m are the ONLY q, r with x == q * m + r and 0 <= r < m
//   (DivModUnique), then two consequences: adding k * m keeps the remainder (ModAddMul), and the
//   remainder of a product depends only on the factors' remainders (ModMul). There is no standard
//   library; later problems ship these three as GIVEN. Expect "out of resource" as the first error.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// Multiplying by c >= 0 keeps the order: the one nonlinear fact, on bare variables.
lemma MulLe(a: int, b: int, c: int)
  requires a <= b && c >= 0
  ensures a * c <= b * c
{
}

/* SKELETON · DivModUnique
  1. The verifier knows x / m and x % m decompose x (R1), not that they are the only pair that
     does. So compare q with x / m.                                                           R1
  2. A helper lemma of your own, above DivModUnique (outside the spec): one nonlinear fact,
     "multiplying by c >= 0 keeps the order", on bare variables. It needs an empty body. It is
     the robust route, not the only one: an inline assert of the same fact may or may not
     verify, depending on how it is written (Traps).                                          R2
  3. Case split: q > x / m, then q < x / m (q == x / m needs nothing). In each branch, call the
     helper so that it says q * m is at least one whole m away from (x / m) * m. With
     0 <= r < m and 0 <= x % m < m that contradicts x == q * m + r, so the branch is done.
     (W1 is the same shape: one helper call per branch.)                                      R3, W1
  Checkpoints. Empty body: "Verification out of resource (DivModUnique)". Either branch without
  its helper call: the same.
*/

// BEGIN SPEC
lemma DivModUnique(x: int, m: int, q: int, r: int)
  requires m > 0 && 0 <= r < m && x == q * m + r
  ensures x / m == q && x % m == r
// END SPEC
{
  // WHY: the verifier knows x == (x / m) * m + x % m, but not that the pair is unique.
  if q > x / m {
    MulLe(x / m + 1, q, m);
  } else if q < x / m {
    MulLe(q + 1, x / m, m);
  }
}

/* SKELETON · ModAddMul
  1. One call of DivModUnique at arguments you choose: x := a + k * m, with the quotient and
     remainder that a + k * m visibly has once you write a == (a / m) * m + a % m. Its requires
     become goals at those arguments (R1 and multiplying out prove them), and its ensures then
     say what (a + k * m) % m is.                                                             R2, R1
  Checkpoint. Empty body: "Verification out of resource (ModAddMul)".
*/

// BEGIN SPEC
lemma ModAddMul(a: int, k: int, m: int)
  requires m > 0
  ensures (a + k * m) % m == a % m
// END SPEC
{
  DivModUnique(a + k * m, m, a / m + k, a % m);
}

/* SKELETON · ModMul
  1. Name the pieces: quotients qa, qb and remainders ra, rb of a and b (R1's decomposition).  R1
  2. Multiply out (qa * m + ra) * (qb * m + rb) and collect everything except ra * rb as k * m.
     Write it as `var k := …;` and `assert a * b == ra * rb + k * m;`. The verifier proves that
     line by itself when k is right. (W2 is the same move with one factor decomposed.)        R4, W2
  3. One call of ModAddMul at (ra * rb, k, m).                                                R2
  Checkpoints. Without the call: "Verification out of resource (ModMul)". With the quotients
  named, without the assert of step 2: the same. A wrong k: "assertion might not hold" on the
  assert of step 2.
*/

// BEGIN SPEC
lemma ModMul(a: int, b: int, m: int)
  requires m > 0
  ensures (a * b) % m == ((a % m) * (b % m)) % m
// END SPEC
{
  var qa, ra, qb, rb := a / m, a % m, b / m, b % m;
  var k := qa * b + ra * qb;
  assert a * b == ra * rb + k * m;
  ModAddMul(ra * rb, k, m);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The verifier knows x == (x / m) * m + x % m (R1) but not uniqueness. A q other than x / m
    is a whole m away from it: split on the comparison (R3) and get the gap from a nonlinear
    helper (R2). The other two lemmas are calls at chosen arguments (R2), ModMul after a
    decomposition (R4, W2).
H2. Helper: lemma MulLe(a: int, b: int, c: int) requires a <= b && c >= 0 ensures a * c <= b * c,
    called once per branch of DivModUnique. ModAddMul: DivModUnique with the candidate quotient
    a / m + k. ModMul: a * b == ra * rb + k * m, then ModAddMul.
H3. if q > x / m { MulLe(x / m + 1, q, m); } else if q < x / m { MulLe(q + 1, x / m, m); }
    DivModUnique(a + k * m, m, a / m + k, a % m);
    k := qa * b + ra * qb  (assert a * b == ra * rb + k * m; then ModAddMul(ra * rb, k, m);)
*/
