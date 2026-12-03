// M006 | McCarthy 91: termination needs the postcondition | 10-15 min | decreases on int, nested recursion, intrinsic postcondition, lemma decreases
// GOAL
//   M is McCarthy's 91 function on integers n: M(n) = n - 10 when n > 100, and M(M(n + 11))
//   otherwise. Its body is frozen: make Dafny accept M as terminating by writing its ensures and
//   decreases clauses on the editable lines between M's two spec regions. Then prove Closed: M(n)
//   is n - 10 above 100, and 91 otherwise. For M a lower bound on M(n) is enough, and then Closed
//   is an induction you write. (The exact closed form as M's ensures also verifies and makes
//   Closed's body empty, but it skips the lemma half of the lesson.) Closed is {:induction false}:
//   Dafny's automatic induction is off (it would prove Closed from a decreases clause alone), so
//   the induction hypothesis is a recursive call you write. `requires` is banned: `requires false`
//   on M and on Closed would make both vacuous.
// BANNED: requires
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the lemma below each have a SKELETON: the order in which those entries are used.

/* SKELETON · M
  1. Without clauses Dafny measures M by n, which goes UP at the inner call M(n + 11). Write a
     measure: the distance from n to the point where the recursion stops, an int expression that
     is >= 0 whenever a call happens (n <= 100 there) and drops at the inner call.        R1
  2. The outer call M(M(n + 11)) has the VALUE of M(n + 11) as its argument. For the measure to
     drop there, M(n + 11) must be bigger than n. Work out M(n + 11) by hand in both cases
     (n + 11 > 100, and n + 11 <= 100 assuming the closed form): it is always > n.
  3. Give that fact to the verifier as an ensures of M: a lower bound on M(n) of the shape
     M(n) >= n - …, which at n + 11 says M(n + 11) > n. Inside M's body the verifier knows M's
     ensures at every recursive call, so the outer call's measure drops. The exact closed form
     works too, but a bound is enough (as in W1).                                         R2
  Checkpoints. No clauses: "cannot prove termination; try supplying a decreases clause" and
  "decreases expression must be bounded below by 0", at the inner call. The measure of step 1
  without the ensures of step 3: "decreases clause might not decrease", at the outer call.
  A measure that is negative at n = 100, where a call still happens (99 - n): "decreases
  expression must be bounded below by 0", at the inner call.
*/

// BEGIN SPEC
function M(n: int): int
// END SPEC
  ensures M(n) >= n - 10   // WHY: the outer call's measure drops only if M(n + 11) > n
  decreases 101 - n
// BEGIN SPEC
{
  if n > 100 then n - 10 else M(M(n + 11))
}
// END SPEC

/* SKELETON · Closed
  1. Closed's induction goes UP, from n to bigger arguments, so the lemma needs a measure too:
     write the same decreases clause as M's on a line between END SPEC and the {.          R3
  2. Case n > 100: M unfolds to n - 10 by itself; nothing to write.
  3. Case n <= 100: M(n) is M(v) with v = M(n + 11). Two recursive calls, in either order:
       the induction hypothesis at n + 11: the value v                                   R3
       the lemma at the computed value v, to rewrite the outer M(v)                      R4
     The call at v needs v > n for its measure to drop: M's ensures says so (as in W2).
  (If you gave M the exact closed form as its ensures, Closed holds with an empty body.)
  Checkpoints. Empty body, or without either call: "a postcondition could not be proved on this
  return path", on Closed's ensures. The two calls swapped: still verifies. Without the decreases
  line: "cannot prove termination; try supplying a decreases clause" and "decreases expression
  must be bounded below by 0", at the call at n + 11.
*/

// BEGIN SPEC
lemma {:induction false} Closed(n: int)
  ensures M(n) == if n > 100 then n - 10 else 91
// END SPEC
  decreases 101 - n
{
  if n <= 100 {
    Closed(n + 11);
    Closed(M(n + 11));
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Which argument does the recursion climb towards, and what is the distance to it? For the
    outer call, what do you know about M(n + 11), and where must that knowledge live?
H2. M: decreases on the distance to 101 (R1) plus a lower bound on M(n) as an ensures (R2, as in
    W1). Closed: the same decreases (R3) and the lemma at the value M(n + 11) (R4), as in W2, plus
    the induction hypothesis at n + 11 (R3), which W2 does not need.
H3. M:  ensures M(n) >= n - 10   decreases 101 - n
    Closed:  decreases 101 - n  and, when n <= 100:  Closed(n + 11); Closed(M(n + 11));
*/
