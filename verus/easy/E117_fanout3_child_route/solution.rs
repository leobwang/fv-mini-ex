// E117 | Route a key in a fan-out-3 node | 1-2 min | if-else chain, <==> postconditions, half-open separator ranges, B+-tree routing
// GOAL
//   An internal B+-tree node of fan-out 3 (at most 3 children) stores two separator keys
//   s0 < s1 (u64). Child 0 holds the keys k < s0, child 1 the keys s0 <= k < s1, and child 2
//   the keys s1 <= k: each child's range is half-open, so a key equal to a separator belongs
//   to the child on its right. Return r, the index of the child whose range holds k.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · route3
  1. One if-else chain on k with three branches, testing the separators from left to right:
     first k against s0, then (in the else branch, which already knows s0 <= k) k against s1.
     Each branch returns one child index, a usize literal.                                   R1
  2. Each `r == c <==> …` clause is two goals (R2): the branch that returns c must be the
     only one reached by those keys, and every key of that range must reach it.             R2
  3. The tests are strict `<`, so a key equal to s0 or s1 falls through to the next branch,
     the child on its right (R3).                                                             R3
  4. Nothing to add for the first branch's `r == 2` clause: it needs k < s1, which follows
     from k < s0 and the `requires` s0 < s1 (R4).                                             R4
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the middle test
  (`if k < s0 { 0 } else { 2 }`): "postcondition not satisfied" on `r == 1 <==> …` and on
  `r == 2 <==> s1 <= k`. With `k <= s0` in the first test: the same on `r == 0 <==> k < s0`
  and on `r == 1 <==> …`. Testing s1 first: the same on `r == 0` and `r == 1`. Writing the
  test as `s0 <= k < s1`: "cannot use `vstd::prelude::spec_chained_cmp` in executable
  context", before verification.
*/
// BEGIN SPEC
fn route3(s0: u64, s1: u64, k: u64) -> (r: usize)
    requires
        s0 < s1,
    ensures
        r < 3,
        r == 0 <==> k < s0,
        r == 1 <==> s0 <= k < s1,
        r == 2 <==> s1 <= k,
// END SPEC
{
    // WHY: strict `<`: a key equal to a separator must fall through to the child on its right.
    if k < s0 { 0 } else if k < s1 { 1 } else { 2 }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three children, three branches of one if-else chain (R1). Read each `<==>` clause as "this
    index is returned for exactly these keys" (R2).
H2. Test the separators in increasing order: the else branch of the first test already knows
    s0 <= k, so it needs only one more comparison (R1). Use strict `<`: equal keys go right (R3).
H3. if k < s0 { 0 } else if k < s1 { … } else { … }
*/
