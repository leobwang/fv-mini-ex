// E028 | Choose a witness | 1-3 min | choose
// GOAL
//   Define zero_index(s) as some index holding 0 (when one exists).
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The spec fn and the lemma below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · zero_index
  1. The body is one spec expression: choose an index i: int with a condition on i.             R1
  2. The condition holds everything the lemma below needs to know about the chosen index (its
     range and its value) and nothing else: choose promises its condition for its pick, and
     no more. The s[i] in the condition is also the trigger term choose needs.                  R2
  Checkpoints. With the placeholder 0: "postcondition not satisfied" in zero_index_ok on
  s[zero_index(s)] == 0 (0 is in range, but s[0] need not be 0). With the value part only:
  "postcondition not satisfied" on 0 <= zero_index(s) < s.len() (in spec code s[i] at an
  out-of-range i is some unspecified int, which may be 0, so the pick may be out of range).
  With the range part only: "Could not automatically infer triggers for this quantifier" on
  the choose.
*/
// BEGIN SPEC
spec fn zero_index(s: Seq<int>) -> int
// END SPEC
{
    choose|i: int| 0 <= i < s.len() && s[i] == 0
}

/* SKELETON · zero_index_ok
  1. Nothing to write. The `requires` is the `exists` of the very condition zero_index chooses
     by, so the verifier knows that condition holds for zero_index(s): both ensures follow.     R1
  Checkpoint. With the solution's zero_index the empty body verifies; the "postcondition not
  satisfied" errors of the zero_index checkpoints are reported on this lemma's ensures.
*/
// BEGIN SPEC
proof fn zero_index_ok(s: Seq<int>)
    requires exists|i: int| 0 <= i < s.len() && s[i] == 0,
    ensures
        0 <= zero_index(s) < s.len(),
        s[zero_index(s)] == 0,
// END SPEC
{
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The body of zero_index is a single choose expression (R1); zero_index_ok then needs no
    proof at all.
H2. Choose an index satisfying exactly the property in the requires of zero_index_ok: its range
    and its value, joined with && (R2). That requires is the `exists` which makes choose's promise
    known (R1).
H3. choose|i: int| 0 <= i < s.len() && s[i] == 0
*/
