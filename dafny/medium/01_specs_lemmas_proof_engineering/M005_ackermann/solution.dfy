// M005 | Ackermann | 10-15 min | lexicographic decreases, induction
// GOAL
//   Prove closed forms of Ack(1, n) and Ack(2, n), and make the Drain loop provably terminate
//   (its code is frozen; you add the measure). Both lemmas are {:induction false}: Dafny's
//   automatic induction is off, so the induction hypothesis is a recursive call you write yourself.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma and the method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Ack1
  1. Unfold Ack(1, n) once by hand. n == 0: Ack(0, 1) = 2. n > 0: Ack(0, Ack(1, n - 1)), which
     is Ack(1, n - 1) + 1. The verifier does these unfoldings by itself.
  2. Base case n == 0: nothing to write.
  3. Case n > 0: the induction hypothesis, the closed form at n - 1, is one recursive call.    R1
  Checkpoint. Without the call (or with an empty body): one error, "a postcondition could not
  be proved on this return path", on ensures Ack(1, n) == n + 2.
*/

// BEGIN SPEC
function Ack(m: nat, n: nat): nat
  decreases m, n
{
  if m == 0 then n + 1
  else if n == 0 then Ack(m - 1, 1)
  else Ack(m - 1, Ack(m, n - 1))
}

lemma {:induction false} Ack1(n: nat)
  ensures Ack(1, n) == n + 2
// END SPEC
{
  if n > 0 { Ack1(n - 1); }
}

/* SKELETON · Ack2
  1. Unfold Ack(2, n) once by hand. n == 0: Ack(1, 1). n > 0: Ack(1, Ack(2, n - 1)): the outer
     call is Ack(1, …) applied to the VALUE of the inner one.
  2. Base case n == 0: nothing to write; the verifier evaluates Ack(1, 1) = 3 by itself.
  3. Case n > 0: two lemma calls, in either order (as in W1):
       the induction hypothesis at n - 1: the value of the inner Ack(2, n - 1)                 R1
       Ack1 at that value, to rewrite the outer Ack(1, …)                                      R2
  Checkpoints. Without one or both calls of step 3: one error, "a postcondition could not be
  proved on this return path", on ensures Ack(2, n) == 2 * n + 3. The two calls swapped: still
  verifies.
*/

// BEGIN SPEC
lemma {:induction false} Ack2(n: nat)
  ensures Ack(2, n) == 2 * n + 3
// END SPEC
{
  if n > 0 {
    Ack2(n - 1);
    Ack1(Ack(2, n - 1));
  }
}

/* SKELETON · Drain
  1. The loop body is given. Each pass either lowers n by 1, or lowers m by 1 and resets n to 100,
     so n can go UP. No single variable goes down in every pass.
  2. Write a termination measure where the TODO is: a pair of the two variables, compared
     lexicographically (the first must go down, or stay while the second goes down).
     Which one comes first? (as in W2)                                                       R3, R4
  Checkpoints. Without a clause: "cannot prove termination; try supplying a decreases clause for
  the loop", on the while. The pair in the wrong order: "decreases expression might not decrease"
  plus "decreases expression at index 0 must be bounded below by 0 at end of loop iteration".
  One variable only, the right one: "decreases expression might not decrease".
*/

// BEGIN SPEC
method Drain(m0: nat, n0: nat)
{
  var m, n := m0, n0;
  while m > 0 || n > 0
// END SPEC
    decreases m, n
// BEGIN SPEC
  {
    if n > 0 {
      n := n - 1;
    } else {
      m, n := m - 1, 100;
    }
  }
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Unfold Ack(1, n) and Ack(2, n) once by hand: which smaller instances appear? In Drain: which
    variable can jump up, and what happens to the other one when it does?
H2. Ack1: induction on n, one recursive call (R1). Ack2: induction plus Ack1 at the argument
    Ack(2, n - 1), a computed value (R1 + R2, as in W1). Drain: the pair (m, n) decreases
    lexicographically (R3, R4, as in W2).
H3. Ack2, case n > 0:  Ack2(n - 1); Ack1(Ack(2, n - 1));      Drain:  decreases m, n
*/
