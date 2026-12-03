// M006 | Even/odd mutual recursion | 8-12 min | mutually recursive spec fns, induction, lemma from exec
// GOAL
//   is_even and is_odd are defined in terms of each other. Prove they agree with % 2, then use
//   that to implement a constant-time exec check.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma and the function below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_parity
  1. Make the lemma recursive: `decreases n,` after the ensures (below END SPEC, before `{`).   R1
  2. Case n == 0: both facts follow from the definitions; nothing to write.
  3. Case n > 0: one recursive call on n - 1, written `(n - 1) as nat` and guarded by
     `if n > 0`. Its ensures at n - 1 are the induction hypothesis.                            R1
     is_even(n) unfolds to is_odd(n - 1) and is_odd(n) to is_even(n - 1) (R2): each fact at n
     needs the OTHER fact at n - 1. The lemma states both, so the one call supplies both (R3).
  Checkpoints. Without the recursive call: "postcondition not satisfied" on both ensures
  clauses. Without `decreases n`: "recursive function must have a decreases clause". With the
  call not guarded by `if n > 0`: "could not prove termination" on the call.
*/
// BEGIN SPEC
spec fn is_even(n: nat) -> bool
    decreases n,
{
    if n == 0 { true } else { is_odd((n - 1) as nat) }
}

spec fn is_odd(n: nat) -> bool
    decreases n,
{
    if n == 0 { false } else { is_even((n - 1) as nat) }
}

proof fn lemma_parity(n: nat)
    ensures
        is_even(n) <==> n % 2 == 0,
        is_odd(n) <==> n % 2 == 1,
// END SPEC
    decreases n,
{
    if n > 0 {
        lemma_parity((n - 1) as nat);
    }
}

/* SKELETON · check_even
  1. Call lemma_parity at `n as nat` inside a `proof { }` block: its two ensures become known
     in the exec code after it.                                                                R4
  2. Return the `% 2` test on n (u64 arithmetic, constant time, no loop).
  Checkpoints. Without the step 1 call: "postcondition not satisfied" on the ensures of
  check_even.
*/
// BEGIN SPEC
fn check_even(n: u64) -> (b: bool)
    ensures b == is_even(n as nat),
// END SPEC
{
    proof { lemma_parity(n as nat); }
    n % 2 == 0
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Induction on n (R1). For n > 0, is_even(n) unfolds to is_odd(n - 1) (R2), so the even fact at
    n needs the odd fact at n - 1, and the odd fact at n needs the even fact at n - 1.
H2. That is why lemma_parity states both facts: one recursive call on n - 1 gives both as the
    induction hypothesis (R3), and nothing else is needed. check_even then calls the lemma from
    exec code (R4) and computes the answer with % 2.
H3. lemma_parity:  decreases n,  then  if n > 0 { lemma_parity((n - 1) as nat); }
    check_even starts with  proof { lemma_parity(n as nat); }
*/
