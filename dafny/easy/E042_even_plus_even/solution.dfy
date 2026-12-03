// E042 | Even plus even | 2-3 min | existential elimination
// GOAL
//   Prove both lemmas. Even is an existential, so first *obtain* the witnesses from the
//   hypotheses, then *supply* a witness for the conclusion.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · EvenAdd
  1. Name a witness for each hypothesis: an i with a == 2 * i, and a j with b == 2 * j.
     The verifier already knows that such numbers exist; the such-that line gives each a
     name you can write in a term.                                                            R1
  2. Supply the conclusion's witness: assert that a + b is 2 times a term built from i and j.
     After it, Even(a + b) follows.                                                           R2, W1
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", on ensures Even(a + b). Step 1 without step 2: the same error. Step 2 without
  step 1: the resolution errors "unresolved identifier: i" and "… j", and nothing is verified.
*/

// BEGIN SPEC
ghost predicate Even(n: int) { exists k :: n == 2 * k }

lemma EvenAdd(a: int, b: int)
  requires Even(a) && Even(b)
  ensures Even(a + b)
// END SPEC
{
  var i :| a == 2 * i;
  var j :| b == 2 * j;
  assert a + b == 2 * (i + j);
}

/* SKELETON · EvenTimes
  1. Name the witness of the hypothesis: an i with a == 2 * i.                                 R1
  2. Supply the conclusion's witness: a * b is 2 times a term built from i and b.              R2
  Checkpoints. Empty body, or step 1 alone: one error, "a postcondition could not be proved
  on this return path", on ensures Even(a * b).
*/

// BEGIN SPEC
lemma EvenTimes(a: int, b: int)
  requires Even(a)
  ensures Even(a * b)
// END SPEC
{
  var i :| a == 2 * i;
  assert a * b == 2 * (i * b);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. You know a == 2 * i for some i, but i has no name yet. Which statement names it (R1)?
H2. In each lemma: one such-that line per Even hypothesis (R1), then one assert that writes the
    conclusion's number as 2 * (a term in the names you got) (R2). W1 does both, on squares.
H3. var i :| a == 2 * i;  var j :| b == 2 * j;  then  assert a + b == 2 * (...);  where ... is
    built from i and j. EvenTimes: the first such-that line, then the same shape of assert for a * b.
*/
