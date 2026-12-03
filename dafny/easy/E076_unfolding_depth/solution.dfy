// E076 | Unfolding depth | 1-3 min | fuel, unfolding, assert
// GOAL
//   Pow2(n) is 2 to the power n, defined by recursion (Pow2(n) = 2 * Pow2(n - 1)). Prove
//   Pow2Plus4: Pow2(n + 4) == 16 * Pow2(n) for every natural number n. No induction is needed,
//   only four unfoldings of the definition; the verifier does two of them by itself.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Pow2Plus4
  1. By itself the verifier unfolds Pow2(n + 4) two levels, down to Pow2(n + 2), and it never
     unfolds Pow2(n) upwards. Two levels are missing between Pow2(n + 2) and Pow2(n).         R1
  2. One assert about the middle call Pow2(n + 2) closes the gap. The assert must itself be
     within two levels: relate Pow2(n + 2) to Pow2(n).                                       R2
     (Alternatives: a calc with one line every two levels, W1; or a helper lemma of your own
     with more fuel, called from Pow2Plus4, R3.)
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return path",
  on the ensures. An assert that spans three levels, Pow2(n + 3) == 8 * Pow2(n): "assertion
  might not hold" on that assert. An assert about Pow2(n + 1) instead of Pow2(n + 2): the
  postcondition error again.
*/

// BEGIN SPEC
function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

lemma Pow2Plus4(n: nat)
  ensures Pow2(n + 4) == 16 * Pow2(n)
// END SPEC
{
  assert Pow2(n + 2) == 4 * Pow2(n);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The statement is true and needs no induction. How far does the verifier unfold Pow2(n + 4)
    by itself (R1)? Which call is it stuck at?
H2. Write one assert that mentions the call it is stuck at and reaches down to Pow2(n) within
    two levels (R2).
H3. assert Pow2(n + 2) == 4 * Pow2(n);
*/
