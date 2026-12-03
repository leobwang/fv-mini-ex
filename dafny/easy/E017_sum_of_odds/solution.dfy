// E017 | Sum of odd numbers | 2-3 min | lemma, induction
// GOAL
//   Prove 1 + 3 + ... + (2n-1) == n*n by induction: call the lemma on a smaller n.
//   OddSumIsSquare is marked {:induction false}: Dafny's automatic induction is off, so you write
//   the induction yourself.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · OddSumIsSquare
  1. Induction on n: split on n > 0. The case n = 0 needs nothing: OddSum(0) == 0 == 0 * 0.   R2
  2. For n > 0, the induction hypothesis is a call of the lemma itself on n - 1. It makes
     OddSum(n - 1) == (n - 1) * (n - 1) known; with OddSum(n) == OddSum(n - 1) + (2 * n - 1)
     (one unfolding, known without help) that gives the ensures.                            R1, R2
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path", on ensures OddSum(n) == n * n. The call on n instead of n - 1: "cannot prove
  termination; try supplying a decreases clause". The call on n - 1 outside the if: "value does
  not satisfy the subset constraints of 'nat'".
*/

// BEGIN SPEC
function OddSum(n: nat): nat { if n == 0 then 0 else OddSum(n - 1) + (2 * n - 1) }

lemma {:induction false} OddSumIsSquare(n: nat)
  ensures OddSum(n) == n * n
// END SPEC
{
  if n > 0 { OddSumIsSquare(n - 1); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Base case n == 0 is automatic. What do you need to know about OddSum(n - 1)? A lemma call
    makes such a fact known (R1).
H2. Induction (R2): in the case n > 0, invoke the induction hypothesis by calling the lemma on
    n - 1.
H3. if n > 0 { OddSumIsSquare(…); }
*/
