// E050 | Reveal inside assert-by | 1-2 min | assert by, opaque, reveal
// GOAL
//   Prove ClampSum. Clamp(x) is x limited to the range 0 to 10. Clamp is `opaque`: the verifier
//   sees only its signature until `reveal Clamp();`. Reveal it only inside `assert … by { … }`
//   blocks, so its body stays hidden everywhere else (a top-level reveal also verifies).
//
// GUIDE
//   Entry R1 (the one new construct) and W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · ClampSum
  1. Prove the value of Clamp(5) with an `assert … by { … }` whose block reveals Clamp.        R1
  2. The same for Clamp(20), in a second block: the first block's reveal ends at its closing
     brace, so after it Clamp's body is hidden again.                                          R1
  3. Nothing more: the two asserted values are known after their blocks, and the ensures
     follows from them by arithmetic. (A top-level reveal would also verify, but leaks: W1.)
  Checkpoints. Step 1 only: one error, "a postcondition could not be proved on this return
  path", on the ensures. Step 2 as a plain `assert Clamp(20) == 10;` with no block: "assertion
  might not hold" on that assert. A block without the reveal: "assertion might not hold" on
  that block's assert. A `;` after a block's closing brace: the parse error "rbrace expected".
*/

// BEGIN SPEC
opaque function Clamp(x: int): int { if x < 0 then 0 else if x > 10 then 10 else x }

lemma ClampSum()
  ensures Clamp(5) + Clamp(20) == 15
// END SPEC
{
  assert Clamp(5) == 5 by { reveal Clamp(); }
  assert Clamp(20) == 10 by { reveal Clamp(); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Clamp is opaque: nothing about Clamp(5) or Clamp(20) is known until a reveal (R1).
H2. One `assert … by { reveal Clamp(); }` per value you need. After the block only the asserted
    fact is known, not Clamp's body (R1; W1 shows the top-level reveal that leaks).
H3. assert Clamp(5) == 5 by { reveal Clamp(); }   and the same for Clamp(20).
*/
