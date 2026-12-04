// E128 | Accepted draft prefix | 2-3 min | while with a two-part && guard, negated guard as maximality, loop isolation
// GOAL
//   Greedy speculative decoding (Leviathan et al., greedy case only). A small draft model proposes
//   the tokens draft[0..n), n = draft.len(); one forward pass of the large target model gives
//   target[i], the target's own greedy token at position i (target.len() >= n). Token ids are u32.
//   Return k, the number of draft tokens accepted: draft[i] == target[i] for every i < k, and the
//   scan stopped for a reason: k == n, or draft[k] != target[k] (the first disagreement).
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · accepted_len
  1. A counter k: usize = 0 and one while loop that goes on while there is a draft token left
     AND it agrees with the target: two conjuncts joined by &&, the bounds test first, so the
     index read after it is in bounds (R1). The body is k = k + 1;
     the measure decreases draft.len() - k.                                                   R1
  2. Invariants. Inside the loop the `requires` are not known, also not in the guard (R3):
       draft.len() <= target.len()     restated from `requires`, so target[k] is in bounds    R3
       k <= draft.len()                the bound that turns the negated guard into k == n     R1
       every draft token before k agrees with the target:  forall|i: int| 0 <= i < k ==> …    R2
  3. After the loop the invariants and the negated guard are the three postconditions
     (W1 is the same shape on one sequence): return k.
  Checkpoints. Without the restated `requires`: "precondition not satisfied" on target[k] in the
  guard. Without k <= draft.len(): "postcondition not satisfied" on `k <= draft.len()` and on
  the last ensures. Without the forall: "postcondition not satisfied" on the forall ensures.
  With only `k < draft.len()` as the guard: "invariant not satisfied at end of loop body" on
  the forall. With the conjuncts swapped: "precondition not satisfied" on draft[k] and target[k].
*/
// BEGIN SPEC
fn accepted_len(draft: &Vec<u32>, target: &Vec<u32>) -> (k: usize)
    requires
        draft.len() <= target.len(),
    ensures
        k <= draft.len(),
        forall|i: int| 0 <= i < k ==> draft[i] == target[i],
        k == draft.len() || draft[k as int] != target[k as int],
// END SPEC
{
    let mut k: usize = 0;
    // WHY: the bounds test comes first, so draft[k] and target[k] are read only when k < n.
    while k < draft.len() && draft[k] == target[k]
        invariant
            draft.len() <= target.len(),
            k <= draft.len(),
            forall|i: int| 0 <= i < k ==> draft[i] == target[i],
        decreases draft.len() - k,
    {
        k = k + 1;
    }
    k
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One while loop that stops at the first disagreement or at the end of the draft (R1). The
    third ensures is what the loop's exit says, once the invariant bounds k (W1).
H2. Guard: the bounds test && the agreement test, in that order (R1). Invariants: the restated
    length requires (R3), k <= draft.len() (R1), and "every token before k agrees" (R2). The
    body only increments k: the guard already says the token at k agrees.
H3. while k < draft.len() && draft[k] == target[k]
        invariant draft.len() <= target.len(), k <= draft.len(),
            forall|i: int| 0 <= i < k ==> draft[i] == target[i],
        decreases draft.len() - k,
    { k = k + 1; }
*/
