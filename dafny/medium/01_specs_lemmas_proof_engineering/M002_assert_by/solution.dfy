// M002 | Assert by | 10-15 min | assert by, lemma, termination
// GOAL
//   Find the smallest k with Pow2(k) > x. Termination with the measure x - k needs a fact about
//   Pow2; prove it once as a lemma and bring it in locally with assert ... by. The lemma carries
//   {:induction false}, so Dafny does not prove it by automatic induction: you write the step.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the method below each have a SKELETON: the order in which those entries are used.

/* SKELETON · Pow2Grows
  1. Induction on n, by hand: {:induction false} turns Dafny's automatic induction off.        R1
  2. Base case n == 0: Pow2(0) == 1 > 0 is known by unfolding; nothing to write.
  3. Step case n > 0: call Pow2Grows itself at n - 1, the induction hypothesis
     Pow2(n - 1) > n - 1. With Pow2(n) == 2 * Pow2(n - 1) that gives Pow2(n) > n.
     Guard the call by the case split, as FibGe does in R1.                                   R1
  Checkpoint. Without the recursive call: one error, "a postcondition could not be proved on
  this return path" (related location: ensures Pow2(n) > n).
*/

// BEGIN SPEC
function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

lemma {:induction false} Pow2Grows(n: nat)
  ensures Pow2(n) > n
// END SPEC
{
  if n > 0 { Pow2Grows(n - 1); }
}

/* SKELETON · Log2Above
  1. Start at k := 0 and loop while Pow2(k) <= x. When the loop exits, Pow2(k) > x: the first
     postcondition.
  2. One invariant, "the previous candidate k - 1 was still too small", guarded for the first
     pass (at k == 0 there is no previous candidate, and k - 1 is not a nat):  k == 0 || …
     It is the second postcondition, kept by every pass.
  3. Termination: decreases x - k. Every pass makes it smaller, but it must also stay >= 0,
     and that needs k < x inside the body.                                                    R2
  4. First in the body, before k := k + 1: bring in k < Pow2(k) from Pow2Grows(k) with
     assert ... by. With the guard Pow2(k) <= x, that gives k < x. As in W1.                  R3
  Checkpoints. Without the R3 step: one error, "decreases expression must be bounded below by
  0 at end of loop iteration", on decreases x - k. Without the invariant: "a postcondition could
  not be proved on this return path" (related location: ensures k == 0 || Pow2(k - 1) <= x).
  The invariant without its k == 0 guard: "value does not satisfy the subset constraints of
  'nat'" and "this loop invariant could not be proved on entry", both on the invariant.
*/

// BEGIN SPEC
method Log2Above(x: nat) returns (k: nat)
  ensures Pow2(k) > x
  ensures k == 0 || Pow2(k - 1) <= x
// END SPEC
{
  k := 0;
  while Pow2(k) <= x
    invariant k == 0 || Pow2(k - 1) <= x
    decreases x - k
  {
    assert k < Pow2(k) by { Pow2Grows(k); }
    k := k + 1;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Pow2Grows is R1's pattern: one recursive call on a smaller n. Log2Above counts k up while
    Pow2(k) <= x, like W1's loop. Why can k not run past x?
H2. Pow2Grows: case split n == 0 / n > 0, and call the lemma at n - 1 in the second case (R1).
    Log2Above: the invariant is the second postcondition (the previous k was too small). Inside
    the loop Pow2(k) <= x and k < Pow2(k), so k < x: that makes "decreases x - k" valid (R2).
    Bring in k < Pow2(k) with assert ... by (R3), as in W1.
H3. Log2Above: invariant k == 0 || Pow2(k - 1) <= x
    The k == 0 part covers the first pass. The measure x - k needs no invariant of its own: the
    assert ... by at the top of the body is enough.
*/
