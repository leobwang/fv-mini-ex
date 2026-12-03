// M029 | Linear search | 5-10 min | Option, while, early return, forall [R04]
// GOAL
//   Return the index of the FIRST occurrence of key in v, or None if key does not occur.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · linear_search
  1. Read the contract: a match on r. A `return Some(i)` must prove the Some arm for that i
     (i in range, v[i] == key, no key before i); the final `None` must prove the None arm.     R1
  2. An index i: usize starting at 0 and one loop: while i < v.len(), decreases v.len() - i.     R2
  3. Invariant, what the scan has learned so far: no element before i is key,
       forall|j: int| 0 <= j < i ==> …                                                         R3
     (i <= v.len() may be added but is not needed: after the loop the verifier knows
      i >= v.len(), which already covers every j < v.len().)
  4. In the body: if v[i] == key, return Some(i) at once. The test gives v[i] == key, the
     invariant gives "no key before i". Otherwise i += 1.                                      R4
  5. After the loop return None: the invariant with i >= v.len() is the None arm.             R1
  Checkpoints. Without the R3 invariant: "postcondition not satisfied" twice, at the
  `return Some(i)` and at the final `None` (the ✘ tree marks "no key before i"). Without the R4
  return: "invariant not satisfied at end of loop body" on the R3 invariant. Without the
  decreases: "loop must have a decreases clause". Without i <= v.len(): still verifies.
*/
// BEGIN SPEC
fn linear_search(v: &Vec<i64>, key: i64) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => i < v.len() && v[i as int] == key
                && forall|j: int| 0 <= j < i ==> v[j] != key,
            None => forall|j: int| 0 <= j < v.len() ==> v[j] != key,
        },
// END SPEC
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            forall|j: int| 0 <= j < i ==> v[j] != key,
        decreases v.len() - i,
    {
        if v[i] == key {
            return Some(i);
        }
        i += 1;
    }
    None
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Scan left to right with a while loop (R2) and return Some(i) the moment v[i] == key (R4).
H2. The invariant records what the scan has learned: no key in v[0..i) (R3). It makes the early
    return prove the Some arm, "first" included, and the final None prove the None arm (R1),
    since i >= v.len() after the loop.
H3. invariant forall|j: int| 0 <= j < i ==> v[j] != key,   decreases v.len() - i,
*/
