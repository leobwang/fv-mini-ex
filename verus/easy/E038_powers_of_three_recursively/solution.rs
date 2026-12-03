// E038 | Powers of three, recursively | 2-3 min | recursive exec fn, decreases
// GOAL
//   Decide is_pow3(n) with a recursive exec function mirroring the spec.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · check_pow3
  1. The termination measure goes on its own line between the frozen signature and the body,
     i.e. just below END SPEC: a decreases clause on n.                                         R1
  2. The body is an if / else-if chain with is_pow3's branches, in the same order and with the
     same tests (n == 0, n == 1, n % 3 != 0, the rest). The first three return the spec's value.
  3. The last branch calls check_pow3 on n / 3. The call's ensures is the induction hypothesis:
     it says the result is is_pow3 at n / 3, which is what is_pow3(n) unfolds to there.        R2
  Checkpoints. Without the R1 line: "recursive function must have a decreases clause" at the
  signature. Without the n == 0 branch: "could not prove termination" at the recursive call
  (at n == 0 it would call itself on 0). Without the n == 1 branch, or without the n % 3 != 0
  branch: "postcondition not satisfied" on r == is_pow3(n as nat).
*/
// BEGIN SPEC
spec fn is_pow3(n: nat) -> bool
    decreases n,
{
    if n == 0 {
        false
    } else if n == 1 {
        true
    } else if n % 3 != 0 {
        false
    } else {
        is_pow3(n / 3)
    }
}

fn check_pow3(n: u64) -> (r: bool)
    ensures r == is_pow3(n as nat),
// END SPEC
    decreases n,
{
    if n == 0 {
        false
    } else if n == 1 {
        true
    } else if n % 3 != 0 {
        false
    } else {
        check_pow3(n / 3)
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Follow is_pow3's case split literally: the same branches, in the same order (as W1 does for
    odd_digits).
H2. A fn that calls itself needs a measure: `decreases n,` on the line below END SPEC (R1). In the
    last branch, the recursive call's ensures is the induction hypothesis for n / 3 (R2).
H3. decreases n,   and the last branch:   } else { check_pow3(n / 3) }
*/
