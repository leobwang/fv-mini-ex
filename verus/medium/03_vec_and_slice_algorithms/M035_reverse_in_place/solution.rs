// M035 | Reverse in place | 10-15 min | &mut Vec, swap loop, old(v), final(v) [R07]
// GOAL
//   Reverse v in place: afterwards position i holds what was at position n-1-i.
//   Here n = old(v).len(); old(v) is v at entry and final(v) is v at exit.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · reverse
  1. Read the contract (R1): the ensures speak about final(v) and old(v); in the body `v` is
     the current value. final(v) must keep the length and hold old(v) backwards.
  2. n = v.len(), an index i: usize from 0, and one loop `while i < n / 2` with
     `decreases n / 2 - i`. The guard keeps the mirror index n - 1 - i safe and different
     from i (R2).
  3. Invariants. The loop changes v, so it forgets v's length (R3); it reads entries it has not
     written yet, so it must know they still hold their entry values (R4):
       v.len() == n                          the length, for every v[..] and v.set(..)       R3
       the swapped left part, k < i:         v[k] == old(v)[..]                              R4
       the swapped right part, k < i:        v[n - 1 - k] == old(v)[..]  (mirror index)       R2 R4
       the untouched middle, i <= k < n - i: v[k] == old(v)[k]                               R4
  4. In the body: read v[i] and v[n - 1 - i] into two locals, then write each into the other's
     place (R5, R6); then i += 1.
  5. After the loop the left part, the right part and (for odd n) the middle cover every index:
     the postconditions follow, nothing more to add. (`n == old(v).len()` and `i <= n / 2` are
     not needed in the invariant: after the loop Verus still knows n == old(v).len().)
  Checkpoints. Without `v.len() == n`: "precondition not satisfied" on `v[i]` and on
  `v[n - 1 - i]`, and the length postcondition fails. Without the untouched middle: "invariant
  not satisfied at end of loop body" on both swapped parts, and the second postcondition fails.
  Without either swapped part: "postcondition not satisfied" on the second ensures. Without the
  decreases: "loop must have a decreases clause".
*/
// BEGIN SPEC
fn reverse(v: &mut Vec<i64>)
    ensures
        final(v).len() == old(v).len(),
        forall|i: int| 0 <= i < old(v).len() ==> final(v)[i] == old(v)[old(v).len() - 1 - i],
// END SPEC
{
    let n = v.len();
    let mut i: usize = 0;
    while i < n / 2
        invariant
            v.len() == n,
            forall|k: int| 0 <= k < i ==> v[k] == old(v)[n - 1 - k],
            forall|k: int| 0 <= k < i ==> v[n - 1 - k] == old(v)[k],
            forall|k: int| i <= k < n - i ==> v[k] == old(v)[k],
        decreases n / 2 - i,
    {
        let a = v[i];
        let b = v[n - 1 - i];
        v.set(i, b);
        v.set(n - 1 - i, a);
        i += 1;
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Swap v[i] with its mirror v[n-1-i] for i < n/2 (R2), reading both into locals before writing
    either (R6, R5).
H2. The invariant splits v into three regions, each related to old(v) (R4): the swapped left part
    [0, i), the swapped right part (the mirrors n-1-k of k < i), and the untouched middle
    [i, n - i). Also keep v.len() == n (R3).
H3. forall|k: int| 0 <= k < i ==> v[k] == old(v)[n - 1 - k],
    forall|k: int| 0 <= k < i ==> v[n - 1 - k] == old(v)[k],
    forall|k: int| i <= k < n - i ==> v[k] == old(v)[k],
*/
