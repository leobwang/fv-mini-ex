// E091 | A composite witness | 1-2 min | ghost predicate, refuting a forall, witness, trigger term
// GOAL
//   IsPrime(n) says that n >= 2 and that no d with 2 <= d < n divides n (n % d != 0, Dafny's
//   remainder; d is positive there). It is this topic's shared definition, a ghost predicate (for
//   specs and proofs only). Prove that 91 is not prime. Integers only, as everywhere in this topic.
//
// GUIDE
//   Entries R1–R2 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · NotPrime91
  1. `!IsPrime(91)` unfolds by itself to "91 < 2, or some d with 2 <= d < 91 has 91 % d == 0":
     a goal that asks for ONE counterexample to the forall. The verifier tries no candidate d on
     its own.                                                                                 R1
  2. Find a divisor of 91 and mention it in the shape of the forall's body: the term `91 % d`
     with your d as a number. An assert about that remainder is the usual way.          R1, R2, W1
  Checkpoints. The empty body: "a postcondition could not be proved on this return path", with
  the ensures as related location. `assert 91 == 7 * 13;` alone: the same error (it mentions no
  remainder). An assert about `91 % d` for a d that does not divide 91: the same error.
*/

// BEGIN SPEC
ghost predicate IsPrime(n: int) { n >= 2 && forall d :: 2 <= d < n ==> n % d != 0 }

lemma NotPrime91()
  ensures !IsPrime(91)
// END SPEC
{
  // WHY: the verifier never searches for a divisor; the term 91 % 7 instantiates the forall.
  assert 91 % 7 == 0;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. 91 has a divisor between 2 and 90. The verifier will not look for it: you name it (R1).
H2. Refuting a forall takes one counterexample, mentioned as the term the forall's body uses:
    here `91 % d` for your d (R2, W1). Mentioning the product 7 * 13 is not enough.
H3. assert 91 % _ == 0;  with 7 or 13 in the gap (7 * 13 == 91).
*/
