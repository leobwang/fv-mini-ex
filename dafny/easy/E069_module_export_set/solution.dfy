// E069 | Use only what is exported | 2-3 min | module, import, export set
// GOAL
//   Module Counter's export set REVEALS Zero (other modules see its body, 0) but only PROVIDES
//   Next and NextGrows (they see the signatures and the ensures, not Next's body x + 1). Client
//   imports Counter under the name C. Prove TwoSteps inside Client from what C exports.
//
// GUIDE
//   Entry R1 (the one new construct) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · TwoSteps
  1. Inside Client, Next is a function with no known body: everything you learn about it comes
     from calls to the exported lemma C.NextGrows. Zero is revealed, so C.Zero() == 0 is known. R1
  2. One call per application of Next in the ensures: first at the inner argument, which gives
     C.Next(C.Zero()) > C.Zero() == 0, then at the outer argument C.Next(C.Zero()). The two
     facts chain to the goal.                                                                 R1, W1
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path", on the ensures. Only the first call, or only the second: the same error.
  `reveal C.Next();` is accepted but changes nothing: the same error.
*/

// BEGIN SPEC
module Counter {
  export provides Next, NextGrows reveals Zero

  function Zero(): int { 0 }
  function Next(x: int): int { x + 1 }
  lemma NextGrows(x: int) ensures Next(x) > x {}
}

module Client {
  import C = Counter

  lemma TwoSteps()
    ensures C.Next(C.Next(C.Zero())) > 0
// END SPEC
  {
    C.NextGrows(C.Zero());
    C.NextGrows(C.Next(C.Zero()));
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The ensures is true, but inside Client the verifier cannot see Next's body: what may it use
    instead (R1)?
H2. Call the provided lemma once for each Next in the goal, inner one first (W1).
H3. C.NextGrows(C.Zero());  then  C.NextGrows(C.Next(C.Zero()));
*/
