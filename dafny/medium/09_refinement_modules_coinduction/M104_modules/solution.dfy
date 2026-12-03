// M104 | Modules | 10-12 min | module, import, export
// GOAL
//   MathLib exports Abs abstractly: clients see its lemmas but not its body. Implement the
//   library, then the two clients using only what is exported.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · Abs
  1. Inside MathLib every body is visible (R1), so write Abs's body with the sign split:
     an if-then-else on x < 0. The three lemmas below are proved by that body alone.         R1
  2. The export line is frozen: clients get Abs's signature and the lemmas' ensures, but
     not this body (R1; `reveals`, R2, would export it).                                     R1, R2
  Checkpoints. The stub body 0: one error in MathLib, "a postcondition could not be proved on
  this return path" for AbsNonNeg (related location: Abs(x) == x || Abs(x) == -x). Body x
  (no sign split): the same error twice, for AbsNonNeg (at Abs(x) >= 0) and for AbsNeg.
*/

// BEGIN SPEC
module MathLib {
  export provides Abs, AbsNonNeg, AbsNeg, AbsTriangle

  function Abs(x: int): int
// END SPEC
  {
    if x < 0 then -x else x
  }

/* SKELETON · AbsNonNeg
  1. Nothing to add: inside MathLib the verifier unfolds Abs (R1), so `{}` proves it once Abs
     is right.                                                                               R1
  Checkpoint: with a correct Abs (the sign split), `{}` verifies; with the stub's Abs (0), it fails.
*/

// BEGIN SPEC
  lemma AbsNonNeg(x: int) ensures Abs(x) >= 0 && (Abs(x) == x || Abs(x) == -x)
// END SPEC
  {}

/* SKELETON · AbsNeg
  1. Nothing to add, as for AbsNonNeg: `{}` with Abs's body visible (R1).                     R1
  Checkpoint: with Abs(x) = x it fails ("a postcondition could not be proved").
*/

// BEGIN SPEC
  lemma AbsNeg(x: int) ensures Abs(-x) == Abs(x)
// END SPEC
  {}

/* SKELETON · AbsTriangle
  1. Nothing to add: `{}`, by case analysis on the two signs, done by the verifier (R1).      R1
  Checkpoint: with a correct Abs (the sign split), `{}` verifies.
*/

// BEGIN SPEC
  lemma AbsTriangle(x: int, y: int) ensures Abs(x + y) <= Abs(x) + Abs(y)
// END SPEC
  {}
}

/* SKELETON · Dist
  1. `import opened MathLib`: Abs and the lemmas are written unqualified (R3). Abs's body is
     hidden here (R1): no fact about Abs(a - b) is known until a lemma call supplies it.      R1, R3
  2. Call the exported lemma that says Abs is nonnegative, at the argument a - b.             R1, W1
  3. Assign d the value Abs(a - b).                                                           W1
  Checkpoints. Without the lemma call: one error, "a postcondition could not be proved on this
  return path" (related location: d >= 0). Without the assignment: that error for both halves
  of the ensures, and "out-parameter 'd' ... might be uninitialized".
*/

// BEGIN SPEC
module Client1 {
  import opened MathLib

  method Dist(a: int, b: int) returns (d: int)
    ensures d >= 0 && d == Abs(a - b)
// END SPEC
  {
    AbsNonNeg(a - b);
    d := Abs(a - b);
  }
}

/* SKELETON · DistTriangle
  1. `import M = MathLib`: every name carries the alias, M.Abs, M.AbsTriangle (R4). The
     body of M.Abs is hidden (R1).                                                           R1, R4
  2. One call to the exported triangle lemma, at two arguments whose sum is a - c: the two
     differences on the right-hand side (as in W2, with the arguments chosen from the goal).  R4, W2
     The verifier sees by itself that their sum equals a - c (W2's probe), so an assert of
     that equation is optional.
  Checkpoints. Without the lemma call: one error, "a postcondition could not be proved on this
  return path". An extra `assert (a - b) + (b - c) == a - c;` is not needed: the call alone
  verifies.
*/

// BEGIN SPEC
module Client2 {
  import M = MathLib

  lemma DistTriangle(a: int, b: int, c: int)
    ensures M.Abs(a - c) <= M.Abs(a - b) + M.Abs(b - c)
// END SPEC
  {
    M.AbsTriangle(a - b, b - c);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Inside MathLib, Abs's body is visible (R1), so the three lemmas are `{}` once Abs is right.
H2. In the clients Abs's body is hidden by `export provides` (R1): every fact must come from a
    call to an exported lemma, unqualified in Client1 (R3, as in W1) and through the alias M in
    Client2 (R4), at the arguments the goal mentions (W2).
H3. Client1: AbsNonNeg(a - b); d := Abs(a - b);     Client2: M.AbsTriangle(a - b, b - c);
*/
