// M009 | First zero with loop/break | 5-10 min | loop, break, invariant_except_break, loop ensures
// GOAL
//   v is known to contain a 0. Find the first one; the intended loop is `loop` + `break`. Banned:
//   while, for and #[verifier::rlimit] (pass at the checker's limit). An early `return` or a
//   recursive helper also passes the checker, but skips the constructs this exercise practises.
// BANNED: while, for, rlimit
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · first_zero
  1. An index i: usize (start 0) and one `loop` whose body breaks when v[i] == 0 and otherwise
     steps i += 1. After a `loop`, about the variables it changes only its `invariant` and its
     `ensures` are known (the requires and facts on unchanged variables stay known).          R1
  2. invariant_except_break: what holds at the top of every pass, but need not hold after the
     break (R2):
       i < v.len()                                 so v[i] is in bounds                        R2
       a zero still lies ahead:  exists|k: int| i <= k < v.len() && …                          R3
         (the reason i never runs off the end; it also implies the line above)
  3. invariant: what holds always, after the break included (R2):
       no zero so far:  forall|j: int| 0 <= j < i ==> …                                        R2
         (the third postcondition, with the bound r replaced by i)
  4. ensures: what is true at the break, so known after the loop: i is in range and v[i] is 0.  R1
  5. decreases v.len() - i: a `loop` has no guard, so it always needs a measure.               R4
  6. After the loop return i: the loop's ensures and the invariant at the exit give the
     postconditions.
  Checkpoints. Without the R3 clause: "invariant not satisfied at end of loop body" on
  `i < v.len()`. Without the loop's `ensures` (or only its `v[i as int] == 0` line):
  "postcondition not satisfied" on `v[r as int] == 0`. Without the `invariant`: "postcondition
  not satisfied" on the forall postcondition. Without `decreases`: "loop must have a decreases
  clause", reported before any verification.
*/
// BEGIN SPEC
fn first_zero(v: &Vec<u64>) -> (r: usize)
    requires exists|i: int| 0 <= i < v.len() && v[i] == 0,
    ensures
        r < v.len(),
        v[r as int] == 0,
        forall|j: int| 0 <= j < r ==> v[j] != 0,
// END SPEC
{
    let mut i: usize = 0;
    loop
        invariant_except_break
            i < v.len(),
            exists|k: int| i <= k < v.len() && v[k] == 0,
        invariant
            forall|j: int| 0 <= j < i ==> v[j] != 0,
        ensures
            i < v.len(),
            v[i as int] == 0,
        decreases v.len() - i,
    {
        if v[i] == 0 {
            break;
        }
        i += 1;
    }
    i
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Break when v[i] == 0 (R1). Why can i never run off the end? Because a zero still lies ahead
    (R3).
H2. invariant_except_break (R2): i < v.len() and "some zero at index >= i" (R3). invariant (R2):
    no zero before i; it also holds after the break. Loop ensures (R1): i is in range and
    v[i] == 0, true exactly at the break. decreases v.len() - i (R4).
H3. invariant_except_break i < v.len(), exists|k: int| i <= k < v.len() && v[k] == 0,
    invariant forall|j: int| 0 <= j < i ==> v[j] != 0,
    ensures i < v.len(), v[i as int] == 0,  decreases v.len() - i,
*/
