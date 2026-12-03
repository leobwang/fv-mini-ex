// E045 | Ends of a sorted Vec | 1-2 min | spec predicate in requires, Seq::contains
// GOAL
//   Return the minimum and maximum of a non-empty sorted Vec in O(1).
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · ends
  1. What you know: `sorted(v@)` from `requires`. The predicate unfolds into its forall over
     pairs of indices, instantiated at the elements you mention.                              R1
  2. Pick the two candidates in a sorted Vec: which index holds the smallest element, which the
     largest? Read each with an exec index (v.len() > 0 makes both reads, and v.len() - 1,
     safe).
  3. Return them as one tuple: r.0 the smallest, r.1 the largest.                             R3
  4. Nothing more to write: each value was read from v, so its index is the witness the
     `contains` clauses need, and the sorted forall gives both bounds.                        R2
  Checkpoints. Return v[0] as both fields: "postcondition not satisfied" on the forall clause,
  ✘ on `v[i] <= r.1`. Swap the two fields: the same error, ✘ on both bounds. Return a constant
  0 as r.0: "postcondition not satisfied" on `v@.contains(r.0)`. Read v[v.len()]:
  "precondition not satisfied" on the read, and the `contains` clause for r.1 fails too.
*/
// BEGIN SPEC
spec fn sorted(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i <= j < s.len() ==> s[i] <= s[j]
}

fn ends(v: &Vec<u64>) -> (r: (u64, u64))
    requires
        v.len() > 0,
        sorted(v@),
    ensures
        v@.contains(r.0),
        v@.contains(r.1),
        forall|i: int| 0 <= i < v.len() ==> r.0 <= v[i] && v[i] <= r.1,
// END SPEC
{
    (v[0], v[v.len() - 1])
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. In a sorted sequence, where are the extremes? The predicate `sorted` unfolds by itself (R1).
H2. The first and the last element, returned as a tuple (R3). sorted's forall over pairs, at
    (0, i) and (i, v.len() - 1), gives both bounds (R1); each value read from v is its own
    `contains` witness (R2).
H3. (v[0], v[v.len() - 1])
*/
