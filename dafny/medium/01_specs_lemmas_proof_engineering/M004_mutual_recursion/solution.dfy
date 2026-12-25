// M004 | Mutual recursion | 10-15 min | mutually recursive predicates and lemmas
// GOAL
//   Define IsEven and IsOdd in terms of each other, then prove they agree with n % 2. The BANNED
//   line forbids % and / outside the spec. The check does not see the mutual call: a predicate
//   that calls only itself passes too. The lemmas are {:induction false}: Dafny's automatic
//   induction is off, so each proof makes its own recursive call.
// BANNED: %, /
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each predicate and lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · IsEven
  1. Split on n == 0. Base case: 0 is even.                                                    R1
  2. Otherwise n is even exactly when n - 1 is odd: call IsOdd on n - 1, in the else branch,
     so that n - 1 is a nat there. IsOdd calls IsEven back: a mutually recursive group.        R1
  3. No decreases clause: each call goes from n to n - 1, and Dafny's default measure (n)
     covers the whole group.                                                                   R1
  Checkpoints. The body `IsOdd(n - 1)` with no base case: "value does not satisfy the subset
  constraints of 'nat'" at n - 1. Calling IsOdd(n) instead of IsOdd(n - 1): "cannot prove
  termination; try supplying a decreases clause". (Each also makes EvenMod's postcondition fail.)
*/

// BEGIN SPEC
predicate IsEven(n: nat)
// END SPEC
{
  if n == 0 then true else IsOdd(n - 1)
}

/* SKELETON · IsOdd
  1. Split on n == 0. Base case: 0 is not odd.                                                 R1
  2. Otherwise n is odd exactly when n - 1 is even: call IsEven on n - 1.                      R1
  Checkpoints. A wrong base case (0 odd) still verifies here; the error shows up in OddMod: "a
  postcondition could not be proved on this return path" at its body.
*/

// BEGIN SPEC
predicate IsOdd(n: nat)
// END SPEC
{
  if n == 0 then false else IsEven(n - 1)
}

/* SKELETON · EvenMod
  1. {:induction false}: no one does the induction for you; the body makes the recursive call.  R2
  2. n == 0: nothing to write; the definitions and % settle both sides.
  3. n > 0: IsEven(n) unfolds to IsOdd(n - 1), so the fact you need is about IsOdd at n - 1.
     Call the OTHER lemma, OddMod, on n - 1 (not EvenMod), under `if n > 0`.                   R3
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" (related
  location: the ensures). Calling EvenMod(n - 1) instead: the same error. The call without the
  `if n > 0`: "value does not satisfy the subset constraints of 'nat'" at n - 1.
*/

// BEGIN SPEC
lemma {:induction false} EvenMod(n: nat)
  ensures IsEven(n) <==> n % 2 == 0
// END SPEC
{
  if n > 0 { OddMod(n - 1); }
}

/* SKELETON · OddMod
  1. {:induction false} again: the body makes the call.                                        R2
  2. n > 0: IsOdd(n) unfolds to IsEven(n - 1): call EvenMod on n - 1, under `if n > 0`.
     The two lemmas call each other, as the predicates do.                                     R3
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" (related
  location: the ensures).
*/

// BEGIN SPEC
lemma {:induction false} OddMod(n: nat)
  ensures IsOdd(n) <==> n % 2 == 1
// END SPEC
{
  if n > 0 { EvenMod(n - 1); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. 0 is even and not odd; n is even iff n - 1 is odd, and vice versa (R1). The lemmas follow the
    definitions.
H2. Each lemma calls the *other* lemma on n - 1, under `if n > 0`, exactly as R3_tick and
    R3_tock do (R3): the {:induction false} means no one makes that call for you (R2).
H3. predicate IsEven: if n == 0 then true else IsOdd(n - 1)      EvenMod: if n > 0 { OddMod(n - 1); }
*/
