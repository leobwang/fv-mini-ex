// M030 | Last occurrence | 5-10 min | backward scan, usize vs int, underflow
// GOAL
//   Return the index of the LAST occurrence of key, or None if key does not occur.
//   Scan from the right end down to index 0.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · last_index
  1. Start one past the end: i: usize = v.len(), so the scanned part (from i on) is empty.
  2. One loop counting down: while i > 0, with the measure decreases i.                       R1
  3. Invariants. The loop forgets everything it changes, so state what you need:
       i <= v.len()                                 v[i] is in range after the decrement       R3
       nothing from i on is key:  forall|j: int| i <= j < v.len() ==> …                        R4
  4. In the body: decrement first, where the guard has given i > 0 (R2); then read v[i] (R3);
     if it is key, return Some(i) at once (R5): the invariant says nothing right of i is key.
  5. After the loop i == 0, so the second invariant covers all of v: return None.
  Checkpoints. Without the R1 measure: "loop must have a decreases clause". Without
  `i <= v.len()`: "precondition not satisfied" on v[i] and "postcondition not satisfied" at
  `return Some(i)`. Without the R4 invariant: "postcondition not satisfied" at `return Some(i)`
  and at the final `None`. With `while i >= 0` instead of `while i > 0`: "possible arithmetic
  underflow/overflow" on `i - 1`.
*/
// BEGIN SPEC
fn last_index(v: &Vec<i64>, key: i64) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => i < v.len() && v[i as int] == key
                && forall|j: int| i < j < v.len() ==> v[j] != key,
            None => forall|j: int| 0 <= j < v.len() ==> v[j] != key,
        },
// END SPEC
{
    let mut i: usize = v.len();
    while i > 0
        invariant
            i <= v.len(),
            forall|j: int| i <= j < v.len() ==> v[j] != key,
        decreases i,
    {
        i = i - 1;
        if v[i] == key {
            return Some(i);
        }
    }
    None
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start with i = v.len() (one past the end), so the scanned part is empty, and count down with
    `while i > 0 … decreases i` (R1). The guard is what makes `i - 1` safe (R2).
H2. Two invariants: i <= v.len(), so v[i] is in range after the decrement (R3), and "nothing from
    i on is key", the suffix shape of R4. In the body decrement first, then read v[i], and return
    Some(i) as soon as it is key (R5). W1 is the same pattern on another question.
H3. while i > 0
        invariant i <= v.len(), forall|j: int| i <= j < v.len() ==> v[j] != key,
        decreases i,
    body: i = i - 1; then test v[i] == key.
*/
