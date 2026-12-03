// E049 | Opaque function | 1-2 min | opaque function, reveal
// GOAL
//   Clamp(x) is x pushed into the range 0 to 10. It is declared `opaque`, so outside its own
//   body the verifier does not see its definition. Prove ClampRange: Clamp(x) lies in 0 to 10.
//
// GUIDE
//   Entry R1 (the one new construct) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · ClampRange
  1. Make Clamp's body known inside the lemma, as its first statement. From there on the
     verifier sees the if … then … else and checks both bounds on each branch by itself.      R1
  Afterwards, other proofs use ClampRange(x) as a lemma call and never reveal Clamp again.    W1
  Checkpoints. An empty body: two errors "a postcondition could not be proved on this return
  path", one on each half of the chain 0 <= Clamp(x) <= 10 (the related location points at
  each `<=`). The step written after an `assert 0 <= Clamp(x);`: "assertion might not hold"
  on that assert.
*/

// BEGIN SPEC
opaque function Clamp(x: int): int { if x < 0 then 0 else if x > 10 then 10 else x }

lemma ClampRange(x: int)
  ensures 0 <= Clamp(x) <= 10
// END SPEC
{
  reveal Clamp();
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The ensures is true, but the verifier cannot see why: what does `opaque` hide (R1)?
H2. One statement at the start of the body makes Clamp's definition known from there on (R1).
H3. reveal Clamp();
*/
