// E094 | Heap root is the minimum | 2-3 min | recursive proof fn on an int index, decreases, trigger terms
// GOAL
//   A min-heap stored in a sequence s: the entry at index i > 0 has its parent at index
//   parent(i) = (i - 1) / 2 (so the children of k are 2k+1 and 2k+2), and is_heap(s) says every
//   entry is >= its parent's: s[parent(i)] <= s[i] for 0 < i < s.len(). Prove that the root s[0]
//   is <= every entry s[i]. The measure `decreases i` is part of the frozen signature.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_root_min
  1. Base case i == 0: nothing to write, s[0] <= s[0].
  2. Step case, guarded so that the recursive call's argument stays >= 0 (the frozen
     `decreases i` needs 0 <= argument < i, and spec `/` rounds down: parent(0) == -1).       R1
  3. In that branch, call the lemma itself on the parent of i. Its ensures is the induction
     hypothesis s[0] <= s[parent(i)]; is_heap at i gives s[parent(i)] <= s[i].                R2
  4. Write the argument as parent(i), not as the formula it stands for: is_heap's forall
     fires only on terms s[parent(..)] and s[..], and the call's ensures supplies the first.   R3
  Checkpoints. Without step 3 (the empty body): "postcondition not satisfied" on the ensures.
  With the call but no guard: "could not prove termination" and "precondition not satisfied"
  (0 <= i) on the call. With the call on (i - 1) / 2 instead of parent(i): "postcondition not
  satisfied" on the ensures.
*/
// BEGIN SPEC
spec fn parent(i: int) -> int {
    (i - 1) / 2
}

spec fn is_heap(s: Seq<u64>) -> bool {
    forall|i: int| 0 < i < s.len() ==> #[trigger] s[parent(i)] <= #[trigger] s[i]
}

proof fn lemma_root_min(s: Seq<u64>, i: int)
    requires
        is_heap(s),
        0 <= i < s.len(),
    ensures
        s[0] <= s[i],
    decreases i,
// END SPEC
{
    if i > 0 {
        lemma_root_min(s, parent(i));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Follow the parent chain from i up to the root: induction on i, one step per parent (R2).
H2. If i > 0, the lemma at parent(i) gives s[0] <= s[parent(i)], and is_heap at i gives
    s[parent(i)] <= s[i]. Guard the call so its argument stays >= 0 (R1), and pass parent(i)
    itself so is_heap's trigger fires (R3).
H3. if i > 0 { lemma_root_min(s, parent(i)); }
*/
