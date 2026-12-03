// M056 | Fast exponentiation | 15-20 min | invariant, helper lemma, nonlinear [R11]
// GOAL
//   Compute Pow(b, e) by repeated squaring (O(log e) multiplications). Pow is ghost: the ensures,
//   invariants and lemmas may use it, the code may not, so r is built with * alone. The spec
//   cannot check the running time (a linear loop also passes): the squaring loop is the exercise.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · FastPow
  1. Locals x (the base still to raise, start b) and n (the exponent still to go, start e);
     r (start 1) holds the part of the answer already accumulated.                            R1
  2. One loop, while n > 0, with ONE invariant: what is accumulated times what remains is the
     answer, r * (x raised to n) == Pow(b, e)  (the formula is H3). After the loop n == 0,
     so what remains is 1 and r is the answer.                                                R1
  3. In the body, split on the parity of n.                                                   R3
       odd n:  move one factor x into r, and n := n - 1 (the guard gives n > 0, so this is a
               nat). Dafny unfolds Pow one level by itself: this branch needs no step.
       even n: square x and halve n. BEFORE those assignments, call a helper lemma at the
               current x and k = n / 2: squaring the base and halving the exponent changes
               nothing (as in W1, where the call comes before m := m / 2).                    R3
  4. The helper lemma is yours, outside the spec: about Pow(x * x, k) and Pow(x, 2 * k), by
     induction on k (R2).                                                                     R2
  Checkpoints. Without the invariant: "a postcondition could not be proved on this return path"
  (related location: ensures r == Pow(b, e)). Without the lemma call in the even branch, or with
  it after x := x * x, or called at n instead of n / 2: "this invariant could not be proved to be
  maintained by the loop". The helper lemma with an empty body verifies (Dafny finds the
  induction by itself); marked {:induction false}, it needs the recursive call of R2. Calling Pow
  in the code (r := Pow(b, e);): "a call to a ghost function is allowed only in specification
  contexts".
*/

// BEGIN SPEC
ghost function Pow(b: int, e: nat): int { if e == 0 then 1 else b * Pow(b, e - 1) }

method FastPow(b: int, e: nat) returns (r: int)
  ensures r == Pow(b, e)
// END SPEC
{
  var x, n := b, e;
  r := 1;
  while n > 0
    invariant r * Pow(x, n) == Pow(b, e)
  {
    if n % 2 == 1 {
      r := r * x;
      n := n - 1;
    } else {
      PowSquare(x, n / 2);
      x := x * x;
      n := n / 2;
    }
  }
}

lemma PowSquare(x: int, k: nat)
  ensures Pow(x * x, k) == Pow(x, 2 * k)
{
  if k > 0 {
    PowSquare(x, k - 1);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Odd n: move one factor x into r. Even n: square x and halve n (R3). What stays the same
    from one pass to the next? That is the invariant (R1).
H2. One invariant, "accumulated * remaining == answer" (R1). The odd step keeps it by one
    unfolding of Pow. The even step keeps it only with a helper lemma (R2), called at n / 2
    before x and n change (R3, as in W1). Pow is ghost: it goes in the invariant and the lemma,
    never on the right of an assignment.
H3. invariant r * Pow(x, n) == Pow(b, e)
    lemma PowSquare(x: int, k: nat) ensures Pow(x * x, k) == Pow(x, 2 * k)
*/
