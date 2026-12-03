// E015 | Range vector | 2-3 min | Vec::new, push, building a result
// GOAL
//   Build the Vec [0, 1, ..., n-1].
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · range_vec
  1. Start with an empty result: let mut v: Vec<usize> = Vec::new(); (v.len() == 0).       R1
  2. One loop, for i in 0..n, whose body pushes i: entry i of the result is i.         R1, R2
  3. Invariants. Without them the loop forgets what it pushed (R2):
       v.len() == i                     how many pushes so far: the next lands at index i  R2
       every entry pushed so far is right:  forall|j: int| 0 <= j < i ==> v[j] == …        R3
         (the second postcondition, with the bound n replaced by i)
  4. After the loop the invariants at i = n are the postconditions: nothing more to add.
  Checkpoints. Without the entries invariant: "postcondition not satisfied" on the forall
  postcondition. Without the length invariant: "postcondition not satisfied" on v.len() == n,
  and "invariant not satisfied at end of loop body" on the entries invariant. Without the push:
  "invariant not satisfied at end of loop body" on both invariants.
*/
// BEGIN SPEC
fn range_vec(n: usize) -> (v: Vec<usize>)
    ensures
        v.len() == n,
        forall|i: int| 0 <= i < n ==> v[i] == i,
// END SPEC
{
    let mut v: Vec<usize> = Vec::new();
    for i in 0..n
        invariant
            v.len() == i,
            forall|j: int| 0 <= j < i ==> v[j] == j,
    {
        v.push(i);
    }
    v
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Push i in iteration i (R1), and give the loop invariants: without them it forgets what it
    pushed (R2).
H2. Two invariants: the length, v.len() == i (R2), and "every entry pushed so far is right", the
    second postcondition with the bound n replaced by i (R3).
H3. invariant v.len() == i, forall|j: int| 0 <= j < i ==> v[j] == j,
*/
