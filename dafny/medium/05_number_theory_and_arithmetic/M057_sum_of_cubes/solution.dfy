// M057 | Sum of cubes | 15-20 min | nonlinear induction, calc
// GOAL
//   Prove Nicomachus' theorem: 1^3 + ... + n^3 == (1 + ... + n)^2. Nicomachus is marked
//   {:induction false}: Dafny's automatic induction is off, so you write the induction yourself.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Nicomachus
  1. Induction on n (R1): split on n > 0; n = 0 needs nothing. For n > 0 the induction
     hypothesis is the call Nicomachus(n - 1): SumCubes(n - 1) == SumTo(n - 1) * SumTo(n - 1).  R1
  2. A helper lemma of your own, outside the spec region: a closed form of SumTo(m), stated
     without division (2 * SumTo(m) == …). Without {:induction false} on it, Dafny's automatic
     induction proves it with an empty body. Call it at n - 1.                                R2
  3. Once the induction hypothesis and the helper's fact are both in context, the verifier closes
     the goal by itself: the two calls of steps 1 and 2 are the proof. A calc is the readable
     form, and the way to see which step fails when a fact is missing. Name a := SumTo(n - 1), so
     SumTo(n) == a + n, and calc from SumTo(n) * SumTo(n) to SumCubes(n):
       expand (a + n) * (a + n);
       replace a * a by SumCubes(n - 1), with the induction-hypothesis call as that step's hint;
       turn 2 * a * n + n * n into n * n * n with the helper's fact.                          R3
  Checkpoints. The two calls alone, no calc: verifies. Drop either call there: one error, "a
  postcondition could not be proved on this return path" on Nicomachus, which does not say which
  fact is missing. In the calc form, without the step 1 call (the hint): one error, "the
  calculation step between the previous line and this line could not be proved", on the line
  SumCubes(n - 1) + 2 * a * n + n * n. Without the step 2 call: the step that uses the helper's
  fact fails (in the solution, "assertion might not hold" on its hint assert 2 * a == (n - 1) * n).
  The helper marked {:induction false} with its empty body: "a postcondition could not be proved
  on this return path" on the helper.
*/

// BEGIN SPEC
function SumTo(n: nat): nat { if n == 0 then 0 else SumTo(n - 1) + n }

function SumCubes(n: nat): nat { if n == 0 then 0 else SumCubes(n - 1) + n * n * n }

lemma {:induction false} Nicomachus(n: nat)
  ensures SumCubes(n) == SumTo(n) * SumTo(n)
// END SPEC
{
  if n > 0 {
    var a := SumTo(n - 1);
    Gauss(n - 1);
    calc {
      SumTo(n) * SumTo(n);
      == (a + n) * (a + n);
      == a * a + 2 * a * n + n * n;
      == { Nicomachus(n - 1); }
      SumCubes(n - 1) + 2 * a * n + n * n;
      == { assert 2 * a == (n - 1) * n; }
      SumCubes(n - 1) + (n - 1) * n * n + n * n;
      == SumCubes(n - 1) + n * n * n;
    }
  }
}

lemma Gauss(n: nat)
  ensures 2 * SumTo(n) == n * (n + 1)
{}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Induction on n (R1), with SumTo(n) = SumTo(n - 1) + n: expand the square of a sum, and use the
    induction hypothesis on the square of SumTo(n - 1). What is left needs a fact about SumTo.
H2. Write a helper lemma for SumTo's closed form, Gauss: 2 * SumTo(m) == m * (m + 1) (R2, proved
    by automatic induction), and call it at n - 1. With that fact and the induction hypothesis
    (R1) in context the verifier finishes alone. To see the steps, or to find the one that fails,
    write a calc (R3) whose hint for the a * a step is Nicomachus(n - 1); the rest is
    2 * a * n == (n - 1) * n * n and (n - 1) * n * n + n * n == n * n * n.
H3. calc { SumTo(n) * SumTo(n); == (a + n) * (a + n); == a * a + 2 * a * n + n * n;
           == { Nicomachus(n - 1); } SumCubes(n - 1) + 2 * a * n + n * n; == ... }
    with a := SumTo(n - 1) and Gauss(n - 1) called before the calc.
*/
