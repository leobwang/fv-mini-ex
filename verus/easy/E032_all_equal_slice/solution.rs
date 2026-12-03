// E032 | All equal slice | 2-3 min | slices, two-variable forall, <==>
// GOAL
//   Return whether all elements of the slice are equal.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · all_equal
  1. The empty slice first: return true (a slice with no elements has no unequal pair).    R2
  2. Compare every other element with the first: for i in 1..s.len(), reading s[i] and s[0]
     (the range gives 1 <= i < s.len() in the body, so both reads are in bounds).          R1
  3. Invariant: every element scanned so far equals the first one, the shape
     forall|j: int| 0 <= j < i ==> … with #[trigger] on the s@[j] term.                    R3
  4. In the body: if s[i] differs from s[0], return false right there.                     R4
  5. After the loop the invariant at i = s.len() says "everything equals s@[0]"; Verus gets
     the two-variable forall of the postcondition from it by itself: return true.          R5
  Checkpoints. Without the empty case: "invariant not satisfied before loop" on the forall
  invariant. Without the #[trigger]: Verus stops before verifying, with "Could not
  automatically infer triggers for this quantifier". Without the forall invariant:
  "postcondition not satisfied" at the final `true`, ✘ on the `r ==>` direction. Without
  the early `return false`: "invariant not satisfied at end of loop body".
*/
// BEGIN SPEC
fn all_equal(s: &[u64]) -> (r: bool)
    ensures r <==> (forall|i: int, j: int| 0 <= i < s@.len() && 0 <= j < s@.len() ==> s@[i] == s@[j]),
// END SPEC
{
    if s.len() == 0 {
        return true;
    }
    for i in 1..s.len()
        invariant
            forall|j: int| 0 <= j < i ==> #[trigger] s@[j] == s@[0],
    {
        if s[i] != s[0] {
            return false;
        }
    }
    true
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compare every element with the first one, s[0] (R1). The empty slice comes first: when
    1..s.len() may be empty, the verifier does not know i == 1 on entry, so an invariant that
    holds because i starts at 1 cannot be proved before the loop. The early return gives
    s.len() >= 1, and with it i == 1 (R2).
H2. Scan with for i in 1..s.len() and return false at the first element that differs (R4).
    The invariant: everything scanned so far equals s@[0], with #[trigger] on s@[j] (R3).
    "Everything equals s@[0]" gives "every pair is equal"; Verus does that step itself (R5).
H3. invariant forall|j: int| 0 <= j < i ==> #[trigger] s@[j] == s@[0],
*/
