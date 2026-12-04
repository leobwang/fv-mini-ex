// E098 | Cancel a common prefix | 1-2 min | string as seq<char>, slice of a concatenation, sequence equality
// GOAL
//   Prove Cancel: for strings a, x and y, if a + x == a + y then x == y. Text is Dafny's string,
//   which is seq<char>: + concatenates, |s| is the length, s[k..] drops the first k characters.
//   What follows a known prefix is determined: every round-trip proof in this topic (parsers,
//   codes, quoted literals) cancels the part already consumed with this step.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Cancel
  1. The goal x == y is an equation between sequences: the verifier proves it element by element,
     but the hypothesis only speaks of the longer strings a + x and a + y, and the verifier
     never connects x[i] to them by itself.                                                    R2
  2. One assert: x equals the rest of a + x after its first |a| characters, written as a slice.
     The verifier knows that slice is x as soon as it is written down. Through the hypothesis
     the same slice is the rest of a + y, which is y.                                         R1, R2
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", on ensures x == y. Asserting the lengths equal (assert |x| == |y|;) instead: that
  assert verifies and the same postcondition error remains. Asserting the elements equal one
  by one (assert forall i :: 0 <= i < |x| ==> x[i] == y[i];): "assertion might not hold" on
  that assert.
*/

// BEGIN SPEC
lemma Cancel(a: string, x: string, y: string)
  requires a + x == a + y
  ensures x == y
// END SPEC
{
  assert x == (a + x)[|a|..];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Probe what the verifier knows: |x| == |y| is known, the elements of x and y are not (R2's
    probes). Which term built from a + x is equal to x?
H2. Write x as a slice of a + x (R1), and assert that x equals it: the hypothesis then carries the
    slice over to a + y (R2). One assert is enough; you do not need the same line for y.
H3. assert x == (a + x)[|a|..];
*/
