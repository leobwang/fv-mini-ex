// M235 | Bank-conflict checker with broadcast | 15-20 min | <==> result, per-bank table (Vec<bool>, Vec<u32>), exists in a loop invariant, early return with a counterexample
// GOAL
//   Model: shared memory as in the CUDA C++ Programming Guide, compute capability 5.x and later
//   (compute capability: NVIDIA's version number for a GPU architecture; 5.x is Maxwell):
//   32 banks of 4-byte words, and the word at word address w lies in bank(w) = w % 32 (no 64-bit
//   bank mode, no multi-phase 128-bit request). One warp of 32 lanes issues one request: lane l
//   (0 <= l < 32) accesses the word at address words[l]. The request is conflict-free exactly
//   when every two lanes in the same bank access the same word: that word is broadcast, which
//   costs nothing. So the rule is NOT "all banks distinct". Implement is_conflict_free: r is
//   true exactly when conflict_free(words@).
//
// GUIDE
//   Entries R1–R3 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// MODELS: CUDA C++ Programming Guide, Shared Memory (cc 5.x+): successive 32-bit words are assigned to successive banks
pub open spec fn bank(w: int) -> int {
    w % 32
}

// MODELS: CUDA C++ Programming Guide, Shared Memory (cc 5.x+): no bank conflict between threads that access the same 32-bit word
pub open spec fn conflict_free(words: Seq<u32>) -> bool {
    forall|l1: int, l2: int| #![trigger words[l1], words[l2]]
        0 <= l1 < 32 && 0 <= l2 < 32 && bank(words[l1] as int) == bank(words[l2] as int)
            ==> words[l1] == words[l2]
}
// END SPEC

/* SKELETON · is_conflict_free
  Broadcast is free: two lanes of one bank conflict only when their words differ. So one stored
  word per bank, the first one seen there, is enough: every later lane of that bank must match it.
  1. Two tables with one slot per bank: used (has a lane hit this bank yet?) and first (the
     word of the first lane that did). One loop over the lanes, i in 0..32.                 R2
  2. In the body, b = words[i] % 32. A used bank whose first word differs from words[i] is a
     conflict: return false (R1). An unused bank: mark it and store words[i] as its first.
  3. Invariants. Restate words.len() == 32 and both table lengths (loop isolation), then:
       every lane scanned so far is recorded: its bank is used, and that bank's first word
       is its word                                                                      R2 W2
       every used bank was hit by some lane scanned so far (an exists)                   R3 W1
  4. `return true` after the loop: two lanes of one bank both equal that bank's first word
     (the representative of W2, one per bank).                                           R1 W2
     `return false`: the exists names an earlier lane k of bank b, and "recorded" says its
     word is first[b], so lanes k and i are the counterexample. The two invariants together
     are the whole step.                                                               R1 R2 R3
  Checkpoints. Without the exists invariant: "postcondition not satisfied" on
  r <==> conflict_free(words@), at `return false;`. Without the "recorded" invariant: the same
  error twice, at `return false;` and at `true`. Without the restated words.len() == 32:
  "precondition not satisfied" on the reads words[i]. Try a checkpoint on a copy of this file:
  `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
fn is_conflict_free(words: &Vec<u32>) -> (r: bool)
    requires
        words.len() == 32,
    ensures
        r <==> conflict_free(words@),
// END SPEC
{
    let mut used: Vec<bool> = vec![false; 32];
    let mut first: Vec<u32> = vec![0; 32];
    for i in 0..32
        invariant
            words.len() == 32,
            used.len() == 32,
            first.len() == 32,
            // WHY: lane k's bank holds lane k's word, so two scanned lanes of one bank agree.
            forall|k: int| 0 <= k < i ==> used[bank(words[k] as int)] && first[bank(words[k] as int)] == words[k],
            // WHY: without it a used bank has no known lane, and `return false` has no counterexample.
            forall|b: int| 0 <= b < 32 && used[b] ==> exists|k: int| 0 <= k < i && bank(words[k] as int) == b,
    {
        let b = (words[i] % 32) as usize;
        if used[b] {
            if first[b] != words[i] {
                return false;
            }
        } else {
            used.set(b, true);
            first.set(b, words[i]);
        }
    }
    true
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep, per bank, whether some lane has hit it and the word of the first lane that did: W1's
    table plus W2's representative, one representative per bank. A later lane of a used bank
    with a different word is a conflict, so return false there (R1).
H2. Invariants, beside words.len() == 32, used.len() == 32 and first.len() == 32: every lane
    k < i is recorded, used[bank(words[k])] and first[bank(words[k])] == words[k] (R2, W2); and
    every used bank b has a lane k < i with bank(words[k]) == b (R3, an exists). The exists is
    what makes `return false` provable: it names the earlier lane that disagrees with lane i.
H3. The two invariants that carry the proof, beside the three lengths:
        forall|k: int| 0 <= k < i ==> used[bank(words[k] as int)] && first[bank(words[k] as int)] == words[k],
        forall|b: int| 0 <= b < 32 && used[b] ==> exists|k: int| 0 <= k < i && bank(words[k] as int) == b,
    and the check in the body, with b = (words[i] % 32) as usize:
        if used[b] { if first[b] != words[i] { return false; } }
*/
