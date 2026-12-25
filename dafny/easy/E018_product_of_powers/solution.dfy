// E018 | Product of powers | 2-3 min | calc
// GOAL
//   Prove Pow2(a + b + c) == Pow2(a) * Pow2(b) * Pow2(c), where Pow2(n) = 2^n (2 to the power n),
//   with a calc chain whose steps use Pow2Add (already proved: Pow2(a + b) == Pow2(a) * Pow2(b)).
//   ThreePowers is marked {:induction false}: no automatic induction, so the lemma is sure to need
//   a body that supplies the steps.
//   To split this into two sittings: first finish only the step that splits off the last
//   exponent, Pow2(a + b + c) == Pow2(a + b) * Pow2(c). Then split the Pow2(a + b) that is left.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · ThreePowers
  1. One calc chain from the left side, Pow2(a + b + c), to the right side,
     Pow2(a) * Pow2(b) * Pow2(c). Each step gets its own hint.                              R2
     a + b + c parses as (a + b) + c, so the split that matches the term as written takes the
     outer + apart: a + b and c. (Splitting at a and b + c works too: the verifier knows + is
     associative. The steps below follow the split as written.)
  2. First step: split off c. The hint is a call of Pow2Add at the two summands of the outer +;
     the line after it is Pow2(…) * Pow2(c).                                                R1, R2
  3. Second step: split the remaining Pow2(…) the same way, inside the product with Pow2(c).
     The hint is Pow2Add at the two summands left; the line after it is the right side.     R1, R2
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return path",
  on the lemma's opening brace (related location: the ensures). Without the step 2 hint: one
  error, "the calculation step between the previous line and this line could not be proved", on
  the line Pow2(a + b) * Pow2(c). Without the step 3 hint: the same error on the last line,
  Pow2(a) * Pow2(b) * Pow2(c). A one-step calc from the left side straight to the right side, with
  no hint: the same error on that step. Only one of the two Pow2Add calls, as a plain statement
  (either one): no ordinary error, but "Verification out of resource (ThreePowers)" on the
  lemma's name; the verifier lacks the other fact.
*/

// BEGIN SPEC
function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

lemma Pow2Add(a: nat, b: nat)
  ensures Pow2(a + b) == Pow2(a) * Pow2(b)
{
  if a > 0 { Pow2Add(a - 1, b); }
}

lemma {:induction false} ThreePowers(a: nat, b: nat, c: nat)
  ensures Pow2(a + b + c) == Pow2(a) * Pow2(b) * Pow2(c)
// END SPEC
{
  calc {
    Pow2(a + b + c);
    == { Pow2Add(a + b, c); }
    Pow2(a + b) * Pow2(c);
    == { Pow2Add(a, b); }
    Pow2(a) * Pow2(b) * Pow2(c);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. a + b + c parses as (a + b) + c; splitting off c first matches the term as written. A lemma
    call may take any expressions as arguments, such as a + b (R1).
H2. A calc with two steps (R2), each with a Pow2Add hint (R1): first at (a + b, c), then at (a, b).
H3. calc { Pow2(a + b + c); == { Pow2Add(a + b, c); } Pow2(a + b) * Pow2(c); == { Pow2Add(a, b); } ... }
*/
