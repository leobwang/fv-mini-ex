// M008 | Calc chain with inequalities | 15-20 min | calc with >= steps, induction from a nonzero base, nonlinear helper lemma, out of resource
// GOAL
//   Pow2(n) is 2^n: Pow2(0) = 1 and Pow2(n) = 2 * Pow2(n - 1). Prove 2^n >= n^2 for every n >= 4
//   (it fails at n = 3: 8 < 9), by induction that starts at 4. Write the step as a calc chain from
//   Pow2(n) to n * n that mixes == and >= steps. One step compares products of two unknowns
//   (nonlinear arithmetic). With the induction hypothesis about Pow2 in context, the verifier
//   answers "Verification out of resource" there: it gave up, it did not find the step false.
//   Whether it gives up depends on what else is in context, so prove that one fact where nothing
//   else is: in a helper lemma over a plain variable (no Pow2 in it), called as that step's hint.
//   Pow2BeatsSquare is {:induction false}: Dafny's automatic induction is off, so the induction
//   hypothesis is a recursive call you write.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// WHY: a product of two unknowns, isolated over a plain variable: the empty body is proved with
// only k >= 4 in context. In Pow2BeatsSquare, with the induction hypothesis in context, the bare
// step runs out of resource; an inline assert gets through or not depending on where it sits.
lemma SquareAbove(k: nat)
  requires k >= 4
  ensures k * k >= 4 * k
{}

/* SKELETON · Pow2BeatsSquare
  1. The induction starts at 4, not 0. The hypothesis is the lemma at n - 1, and that call must
     meet the requires (n - 1 >= 4), so make it only when n > 4. The base case n = 4 needs no
     code: the verifier works out Pow2(4) by itself.                                       R1
  2. Step case (n > 4): first the induction hypothesis, the call at n - 1, as a statement: its
     fact then holds in every step after it. Then a calc from Pow2(n) to n * n. First step ==:
     Pow2 unfolded once. Next step >=, to 2 * ((n - 1) * (n - 1)), by the hypothesis.     R1, R2
  3. From there to n * n in == and >= steps. Every step is == or >=, so the chain proves
     Pow2(n) >= n * n, the ensures.                                                        R2
  4. On paper the remaining gap is (n - 1) * (n - 1) >= c * (n - 1) for a constant c that makes
     the rest linear. With the hypothesis in context and every step written, that step still
     runs out of resource. Write a helper lemma over one variable k (requires on k, ensures the
     product fact, empty body): its body is proved with only the requires on k in context. Call
     it at n - 1 as the hint of that step.                                                R3, W1
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", on the
  ensures. The chain without the induction hypothesis: "the calculation step between the
  previous line and this line could not be proved", at the line >= 2 * ((n - 1) * (n - 1)). The
  hypothesis alone with no calc, the chain without the helper's hint, or the product fact as an
  inline assert right after the hypothesis: "Verification out of resource (Pow2BeatsSquare)", at
  the lemma's name (the same assert one line up, before the hypothesis, verifies: see the
  cheatsheet's Traps). The guard n > 0 instead of n > 4: "a precondition for this call could not be
  proved", at the recursive call.
*/

// BEGIN SPEC
function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

lemma {:induction false} Pow2BeatsSquare(n: nat)
  requires n >= 4
  ensures Pow2(n) >= n * n
// END SPEC
{
  if n > 4 {
    Pow2BeatsSquare(n - 1);
    calc {
      Pow2(n);
      == 2 * Pow2(n - 1);
      >= 2 * ((n - 1) * (n - 1));
      == (n - 1) * (n - 1) + (n - 1) * (n - 1);
      >= { SquareAbove(n - 1); }
        (n - 1) * (n - 1) + 4 * (n - 1);
      >= n * n;
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Base 4, so the recursive call is guarded by n > 4 (R1). In the step, what must hold for
    2 * (n - 1)^2 >= n^2? Expand n^2 = (n - 1)^2 + 2(n - 1) + 1.
H2. Pow2BeatsSquare(n - 1); then calc { Pow2(n); == 2 * Pow2(n - 1); >= 2 * ((n - 1) * (n - 1));
    == …; >= n * n; } (R1, R2). Split 2 * (n - 1)^2 into (n - 1)^2 + (n - 1)^2 and bound the
    second copy below by a multiple of n - 1: that step is the nonlinear one, and its hint is a
    helper lemma over k (R3, as in W1).
H3. lemma SquareAbove(k: nat) requires k >= 4 ensures k * k >= 4 * k {}
    … == (n - 1) * (n - 1) + (n - 1) * (n - 1);
      >= { SquareAbove(n - 1); } (n - 1) * (n - 1) + 4 * (n - 1);
      >= n * n;
*/
