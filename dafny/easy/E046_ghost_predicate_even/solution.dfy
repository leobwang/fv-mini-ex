// E046 | Ghost predicate vs compiled code | 1-3 min | ghost predicate, ghost vs compiled, witness assert
// GOAL
//   Implement Even: b is true exactly when n is even. IsEven(n) says "n = 2·k for some integer k".
//   It is a ghost predicate (it exists only for the verifier), so Even's code may not call it:
//   compute the answer with a test that runs, and prove it agrees with IsEven.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Even
  1. Assign b a test on n that a program can compute. IsEven cannot be called here: it is
     ghost, and compiled code may mention it only in specification contexts.                  R1
  2. The ensures has two directions. IsEven(n) ==> b the verifier gets by itself from step 1.
     For b ==> IsEven(n) it needs a witness: on the path where b is true, show it the k with
     n == 2 * k (an assert, or a lemma call as in W1).                                         R2, W1
  Checkpoints. Step 1 alone: one error, "a postcondition could not be proved on this return
  path", on ensures b <==> IsEven(n). b := IsEven(n); instead of step 1: the resolution error
  "a call to a ghost predicate is allowed only in specification contexts", and nothing is
  verified. An empty body: "out-parameter 'b' … might be uninitialized at this return point",
  plus that postcondition error.
*/

// BEGIN SPEC
ghost predicate IsEven(n: int) { exists k :: n == 2 * k }

method Even(n: int) returns (b: bool)
  ensures b <==> IsEven(n)
// END SPEC
{
  b := n % 2 == 0;
  if b { assert n == 2 * (n / 2); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. IsEven is ghost, so Even cannot call it. Which test on n can a program run that says the
    same thing (R1)?
H2. Assign b that test. IsEven(n) ==> b then verifies by itself; b ==> IsEven(n) needs a witness k
    on the path where b is true (R2, or a lemma call as in W1).
H3. b := n % 2 == 0;  if b { assert n == 2 * (…); }
*/
