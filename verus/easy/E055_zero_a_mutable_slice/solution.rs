// E055 | Zero a mutable slice | 2-3 min | &mut [T] parameters, index assignment s[i] = x
// GOAL
//   Set the first k entries of s to 0 and leave the rest as they were. s: &mut [u64] is a
//   mutable slice (a borrowed run of u64s inside an array or Vec), s@ its view as a Seq, and
//   old(s) / final(s) its value at entry / exit. Write with index assignment s[i] = 0.
// BANNED: set
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · zero_prefix
  1. One loop: for i in 0..k.                                                                  R2
  2. Invariants. Inside the loop the `requires` are not known, and neither is anything about s
     the invariant does not say (R2):
       k <= s.len()                                restated from `requires`
       s.len() == old(s).len()                     the length is kept                          R2
       the zeroed part:     forall|j: int| 0 <= j < i ==> s@[j] == …
       the untouched part:  forall|j: int| i <= j < s.len() ==> s@[j] == …
  3. In the body, one write: entry i becomes 0.                                                R1
  4. After the loop the invariants at i = k are the postconditions: nothing more to add.
  Checkpoints. Without the restated `requires`: "precondition not met: index in bounds for
  this access" on the write. Without the length invariant: "postcondition not satisfied" on
  the length clause and on the last clause. Without the untouched part: "postcondition not
  satisfied" on the last clause. Without the write: "invariant not satisfied at end of loop
  body" on the zeroed part.
*/
// BEGIN SPEC
fn zero_prefix(s: &mut [u64], k: usize)
    requires k <= s.len(),
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|i: int| 0 <= i < k ==> final(s)@[i] == 0,
        forall|i: int| k <= i < old(s)@.len() ==> final(s)@[i] == old(s)@[i],
// END SPEC
{
    for i in 0..k
        invariant
            k <= s.len(),
            s.len() == old(s).len(),
            forall|j: int| 0 <= j < i ==> s@[j] == 0,
            forall|j: int| i <= j < s.len() ==> s@[j] == old(s)@[j],
    {
        s[i] = 0;
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Like E025 (Clamp all in place), but the write is s[i] = 0 (R1), not a method call.
H2. A for loop over 0..k. The invariant says four things: k still fits, the length is
    unchanged (R2), entries below i are 0, entries from i on are still old(s)'s.
H3. invariant k <= s.len(), s.len() == old(s).len(),
        forall|j: int| 0 <= j < i ==> s@[j] == 0,
        forall|j: int| i <= j < s.len() ==> s@[j] == old(s)@[j],
*/
