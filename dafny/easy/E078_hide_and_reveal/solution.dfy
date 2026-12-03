// E078 | Hide and reveal statements | 1-3 min | hide *, reveal statement, function visibility
// GOAL
//   Sq(x) = x * x and Dbl(x) = 2 * x are ordinary functions on an int x. Prove DoubleSquare:
//   Dbl(Sq(x)) == 2 * x * x. The first statement of its body, `hide *;`, is frozen: from there on
//   the verifier no longer knows the body of any function, so the empty proof fails. Add one
//   statement after it that makes the bodies the goal needs visible again.
//
// GUIDE
//   Entries R1–R2 and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · DoubleSquare
  1. After the frozen `hide *;` the verifier knows Sq and Dbl only by name: the goal mentions
     both, Dbl outside and Sq inside, and neither body is known.                              R1
  2. Bring both bodies back with one reveal statement, right after `hide *;` (one statement per
     function works too, as in W1). Then the goal is plain arithmetic.                        R2, W1
  Checkpoints. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", with the related location the ensures line. Revealing only one of the two
  functions (only Dbl, or only Sq): the same error.
*/

// BEGIN SPEC
function Sq(x: int): int { x * x }

function Dbl(x: int): int { 2 * x }

lemma DoubleSquare(x: int)
  ensures Dbl(Sq(x)) == 2 * x * x
{
  hide *;
// END SPEC
  reveal Sq, Dbl;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `hide *;` removed every function body (R1). Which functions does the ensures mention?
H2. A reveal statement names the functions whose bodies come back from that point on (R2). The
    goal needs both, as W1 needs both Triple and Inc.
H3. reveal Sq, Dbl;
*/
