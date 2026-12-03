// E008 | Powers of two | 2-3 min | recursive spec fn, decreases, nat subtraction
// GOAL
//   Define pow2(n) = 2^n as a recursive spec fn. pow2_facts pins down its meaning
//   (its empty proof goes through once pow2 is right).
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each declaration below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · pow2
  1. The termination measure goes on its own line between the frozen signature and the body,
     i.e. just below END SPEC: a decreases clause on n.                                         R1
  2. The body is one if/else on n == 0. The base case is the value pow2_facts asks for at 0.
  3. The recursive case is the recurrence pow2_facts states for n > 0. Its argument n - 1 is an
     int: cast it back to nat, which is exact because the else branch knows n > 0.              R2
  Checkpoints. Without the R1 line: "recursive function must have a decreases clause" at the
  signature. Without the cast (pow2(n - 1)): "mismatched types", expected `nat`, found `int`.
  With base value 0: "postcondition not satisfied" on pow2_facts' pow2(0) == 1.
*/
// BEGIN SPEC
spec fn pow2(n: nat) -> nat
// END SPEC
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

/* SKELETON · pow2_facts
  Nothing to write: the empty body is the check that pow2 is right. Each ensures clause is pow2
  unfolded one level, and Verus unfolds a spec fn one level by itself (R1's r1_one_level probes).
  Checkpoints. With the stub body 0 or base value 0: "postcondition not satisfied" on
  pow2(0) == 1. With the recursive case pow2((n - 1) as nat) + 2: the same error on the n > 0
  clause.
*/
// BEGIN SPEC
proof fn pow2_facts(n: nat)
    ensures
        pow2(0) == 1,
        n > 0 ==> pow2(n) == 2 * pow2((n - 1) as nat),
// END SPEC
{
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. pow2 needs a base case (n == 0), a recursive case (n > 0), and a termination measure,
    without which Verus rejects the recursive call (R1).
H2. Write the measure on the free line between the frozen signature and `{` (R1). In the else
    branch call pow2 one step down; n - 1 is an int, so cast it (R2). Read both values off
    pow2_facts' ensures.
H3. decreases n,   and the recursive case 2 * pow2((n - 1) as nat).
*/
