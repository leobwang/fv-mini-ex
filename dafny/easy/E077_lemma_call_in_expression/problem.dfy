// E077 | Lemma call inside an expression | 1-2 min | lemma call in expression, function body, division by zero, assert by
// GOAL
//   Pow2(n) = 2^n, and the frozen lemma Pow2Pos(n) proves Pow2(n) > 0. Share(total, n) splits
//   total among 2^n people, rounded down: total / Pow2(n). Its signature and its result are frozen;
//   write the one missing line in the gap between the spec regions so the division verifies.
//   (`if`, `match` and `var` are banned: a guard `if Pow2(n) == 0 then 0 else`, or a local
//   `var n := 0;` that changes what Pow2(n) means, would make it verify without the lemma.)
// BANNED: if, match, var
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Share
  1. Read the stub's error: the division total / Pow2(n) needs Pow2(n) != 0, and nothing in the
     body says so.                                                                              R2
  2. Pow2(n) > 0 needs an induction, which the verifier does not do inside a function body; the
     frozen lemma Pow2Pos already did it. In the gap, call the lemma before the result
     expression, so its ensures is known when the division is checked.                          R1
     (Saying which fact you need, with an assert ... by block around the call, works too.)      R3
  Checkpoints. Without the line (the stub): one error, "possible division by zero", at the `/`
  of total / Pow2(n). The bare fact `assert Pow2(n) > 0;` in the gap, without the lemma: the
  verification of Share runs out of resources.
*/

// BEGIN SPEC
function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

lemma Pow2Pos(n: nat)
  ensures Pow2(n) > 0
{
}

function Share(total: nat, n: nat): nat {
// END SPEC
  // the missing line goes here
// BEGIN SPEC
  total / Pow2(n)
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The error is at the `/`: the verifier must know Pow2(n) != 0 there (R2). Which given lemma
    says so?
H2. A function body cannot hold statements, but a lemma call followed by `;` may come before its
    expression, as DenPos(n); in R1_PerHead. Call the lemma at the same n as the division.
H3. Pow2Pos(n);
*/
