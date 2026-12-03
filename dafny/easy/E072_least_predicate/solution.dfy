// E072 | Even by rules | 2-3 min | least predicate, least lemma, induction on derivations
// GOAL
//   Ev is defined by two rules: 0 is Ev; if n - 2 is Ev, so is n. As a `least predicate`, Ev(n)
//   holds exactly when finitely many rule uses reach n. Prove the least lemma EvIsEven: every Ev
//   number is even. It carries {:induction false}, because Dafny would otherwise prove it by an
//   automatic induction of its own; write the induction on the derivation yourself.
//
// GUIDE
//   Entry R1 (the one new construct) and W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · EvIsEven
  1. Split on the rule that derived Ev(n): n == 0 (the first rule; nothing to prove there), or
     not (then the second rule was used, so n >= 2 and n - 2 has a shorter derivation).      R1
  2. In the second case, call EvIsEven on what that rule used. Inside a least lemma, the call is
     the induction hypothesis for the shorter derivation; it needs no decreases clause.      R1
  Checkpoints. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", on ensures n % 2 == 0. The call at n itself instead of the smaller number: "a
  precondition for this call could not be proved" (reported twice), on requires Ev(n). The call
  without the split: "value does not satisfy the subset constraints of 'nat'" at the argument.
*/

// BEGIN SPEC
least predicate Ev(n: nat) { n == 0 || (n >= 2 && Ev(n - 2)) }

least lemma {:induction false} EvIsEven(n: nat)
  requires Ev(n)
  ensures n % 2 == 0
// END SPEC
{
  if n != 0 { EvIsEven(n - 2); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Ev(n) was derived by one of two rules. Which one, and what did the second rule use (R1)?
H2. Split on n == 0. In the other case call the lemma itself on the number the second rule used:
    inside a least lemma that call is induction on the derivation (R1, as R1_hop's call).
H3. if n != 0 { EvIsEven(n - 2); }
*/
