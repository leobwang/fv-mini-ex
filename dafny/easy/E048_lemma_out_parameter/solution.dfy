// E048 | Lemma that returns its witness | 1-2 min | lemma out-parameter, existential witness
// GOAL
//   n % 3 is the remainder and n / 3 the quotient (rounded down) of n divided by 3. Prove Third,
//   a lemma with an out-parameter k, by giving k a value. Then prove MultipleOfThree by calling
//   Third and binding its result, so that the witness k becomes known.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas below have SKELETONs: the order in which those entries are used.

/* SKELETON · Third
  1. Assign the out-parameter k, as in a method. Its value is the number that times 3 is n;
     the requires says that n is divisible by 3.                                               R1
  Checkpoints. No assignment: "a postcondition could not be proved on this return path" on
  ensures n == 3 * k, and "out-parameter 'k', which is subject to definite-assignment rules,
  might be uninitialized at this return point".
*/

// BEGIN SPEC
lemma Third(n: int) returns (k: int)
  requires n % 3 == 0
  ensures n == 3 * k
// END SPEC
{
  k := n / 3;
}

/* SKELETON · MultipleOfThree
  1. Call Third at n and bind its result to a fresh name: var … := Third(n);. Afterwards
     Third's ensures, at that name, is known, and it is exactly a witness for the exists.      R2
  Checkpoints. No call: "a postcondition could not be proved on this return path" on
  ensures exists j :: n == 3 * j. The call without a name, Third(n);, is rejected before
  verification: "the method returns 1 value but is assigned to 0 variable".
*/

// BEGIN SPEC
lemma MultipleOfThree(n: int)
  requires n % 3 == 0
  ensures exists j :: n == 3 * j
// END SPEC
{
  var k := Third(n);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Third is proved like a method that computes k (R1). MultipleOfThree needs a witness j,
    and Third hands one back (R2).
H2. Third: one assignment to k, using the quotient. MultipleOfThree: one line that calls Third
    and names its result; nothing else, since the call puts n == 3 * (that name) in the context.
H3. Third: k := n / 3;   MultipleOfThree: var k := Third(…);
*/
