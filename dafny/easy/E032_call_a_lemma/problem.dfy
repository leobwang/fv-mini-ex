// E032 | Call a lemma | 1-2 min | lemma call in a method
// GOAL
//   The body computes the right number, but the verifier cannot connect the closed form to
//   the recursive SumTo. Add one statement. SumTo is a ghost function: the ensures and the
//   lemma may use it, the code may not.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Gauss
  1. Call the given lemma about SumTo, at the argument the postcondition mentions. Its ensures
     then link 2 * SumTo(n) to n * (n + 1), and the division by 2 follows.                    R1, R2
     The call may come before or after the assignment to s (its facts are about SumTo).       W1
  Checkpoints. Without the call: one error, "a postcondition could not be proved on this return
  path", on ensures s == SumTo(n). The call after the assignment: verifies. The call at 0
  instead of n: the same postcondition error. At n - 1: "value does not satisfy the subset
  constraints of 'nat'" (n may be 0).
*/

// BEGIN SPEC
ghost function SumTo(n: nat): nat { if n == 0 then 0 else n + SumTo(n - 1) }

lemma SumToFormula(n: nat)
  ensures 2 * SumTo(n) == n * (n + 1)
{
  if n > 0 { SumToFormula(n - 1); }
}

method Gauss(n: nat) returns (s: nat)
  ensures s == SumTo(n)
// END SPEC
{
  // TODO: one line
  s := n * (n + 1) / 2;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The verifier cannot reach the closed form of SumTo by unfolding (R1). Which given lemma
    talks about SumTo?
H2. Call that lemma as a statement in the body (R1), at the argument the ensures mentions (R2),
    before or after the assignment (W1).
H3. SumToFormula(n);
*/
