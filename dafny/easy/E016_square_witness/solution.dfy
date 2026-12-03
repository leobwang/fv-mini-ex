// E016 | A square witness | 1-2 min | lemma, assert
// GOAL
//   Prove the lemma. The verifier will not guess a witness for an existential with
//   multiplication; give it one.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · SquareWitness
  1. Find the witness on paper: a positive k with k * k == 144.
  2. The lemma body is a proof (R1). Write one assert: the body of the existential with k
     replaced by your number. It must contain the product of the witness with itself: that
     term is what the verifier matches against `k * k` in the exists.                       R1, R2
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", on the ensures. Asserting only the `k > 0` part at the witness: the same error.
  Asserting only the `k * k == 144` part at the witness: verifies. The negative root, whole
  body asserted: "assertion might not hold" on its `k > 0` conjunct. The negative root, only
  its `k * k == 144` part asserted: the postcondition error on the ensures (nothing shows a
  k that is also > 0). A number whose square is not 144: "assertion might not hold" on that
  assert.
*/

// BEGIN SPEC
lemma SquareWitness()
  ensures exists k: int :: k > 0 && k * k == 144
// END SPEC
{
  assert 12 > 0 && 12 * 12 == 144;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Which k works? The verifier never guesses it: it must see the term `k * k` with your number
    for k (R2).
H2. In the lemma body (R1), assert the body of the existential with k replaced by the witness,
    as R2 does with Tri(4) == 10.
H3. The witness is 12: an assert of the existential's body at k = 12 (at least its k * k part).
*/
