// E035 | Evaluate by computation | 1-2 min | by (compute)
// GOAL
//   Prove two concrete values of recursive spec fns without unfolding by hand.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · concrete_values
  1. The first clause, pow2(40) == 1099511627776, is a closed term: no variables, only spec fns
     and literals. One assert of exactly that clause, evaluated by Verus's interpreter, proves
     it; a plain assert would unfold pow2 one level only.                                       R1 R2
  2. The second clause, tri(100) == 5050: the same, one line.                                   R1
  3. Nothing else: the ensures follow from the two asserted facts.
  Checkpoints. Without step 1: "postcondition not satisfied" on pow2(40) == 1099511627776.
  Without step 2: "postcondition not satisfied" on tri(100) == 5050. With an empty body: both.
*/
// BEGIN SPEC
spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

spec fn tri(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { n + tri((n - 1) as nat) }
}

proof fn concrete_values()
    ensures
        pow2(40) == 1099511627776,
        tri(100) == 5050,
// END SPEC
{
    assert(pow2(40) == 1099511627776) by (compute);
    assert(tri(100) == 5050) by (compute);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A chain of asserts per clause would work (E009: about 40 for pow2, 100 for tri), but there
    is a one-liner per clause (R1).
H2. Each clause is a closed term, no variables (R2), so the interpreter can evaluate it to true:
    assert the clause itself, evaluated by computation (R1).
H3. assert(pow2(40) == 1099511627776) by (compute); then the same form for the tri clause.
*/
