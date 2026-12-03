// E030 | Division with remainder | 2-3 min | vstd lemma, tuples
// GOAL
//   Return (a / b, a % b) and prove the division identity.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;

verus! {

/* SKELETON · divmod
  1. The answer is the pair (a / b, a % b): return a tuple; the ensures call its parts r.0
     and r.1.                                                                               R3
  2. r.1 < b needs no step: for a positive divisor d the verifier knows x % d < d.
  3. a == b * r.0 + r.1 links `/` and `%` by a VARIABLE divisor, which the verifier does not do
     by itself. Before the returned pair, open a proof block in the exec body and call the vstd
     lemma that states this link (R1). Lemma arguments are int: cast a and b (R2).          R1, R2
  Checkpoints. Without the lemma call: "postcondition not satisfied" on a == b * r.0 + r.1,
  with ✘ old(a) == old(b) * r.0 + r.1 and ✔ r.1 < old(b) in the tree. With a and b passed
  without `as int`: "arguments to this function are incorrect … expected `int`, found `u64`",
  a type error before any verification.
*/
// BEGIN SPEC
fn divmod(a: u64, b: u64) -> (r: (u64, u64))
    requires b > 0,
    ensures
        a == b * r.0 + r.1,
        r.1 < b,
// END SPEC
{
    proof {
        lemma_fundamental_div_mod(a as int, b as int);
    }
    (a / b, a % b)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (a / b, a % b) is the right pair (R3); the verifier just does not link `/` and `%` by the
    variable b on its own.
H2. vstd states that link as lemma_fundamental_div_mod (R1). Call it in a proof block before
    returning the pair, with int arguments (R2).
H3. proof { lemma_fundamental_div_mod(a as int, b as int); }
*/
