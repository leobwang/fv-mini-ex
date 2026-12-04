// M194 | Packed varlen position ids | 15-20 min | nested while loops, index bound inside an invariant forall, trigger on a spec fn term, induction lemma, choose, u32 subtraction
// GOAL
//   FlashAttention's varlen kernels (and vLLM's prefill batches) pack S sequences back to back into
//   one batch of T tokens, with no padding. A vector cu of S + 1 offsets (cu_seqlens) marks them:
//   token i belongs to sequence k when cu[k] <= i < cu[k + 1], written in_seg(cu, k, i). So
//   S = cu.len() - 1 and T = cu.last(). packed(cu) says cu has at least two entries, cu[0] == 0,
//   and every sequence has at least one token: seq_len(cu, k) = cu[k + 1] - cu[k] >= 1.
//   1. position_ids returns pos with pos.len() == T and pos[i] == i - cu[k] for token i of
//      sequence k: the position of the token inside its own sequence (what RoPE rotates by).
//   2. mask_from_positions: take a query token i of sequence k, with position id p = i - cu[k]. Under
//      the block-diagonal causal mask, i may attend to token j exactly when j <= i and some
//      sequence contains both (same_seq(cu, i, j)). Prove that this is j <= i && i - j <= p. By 1,
//      p == pos[i], so the mask can be computed from the position ids alone.
//   Model: one packed batch (one cu_seqlens vector), one thread.
//
// GUIDE
//   Entries R1–R6 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function and the lemma below each have a SKELETON: the order in which those entries are
//   used.

use vstd::prelude::*;

verus! {

/* SKELETON · position_ids
  1. pos starts empty. let s = cu.len() - 1 (the number of sequences), and an outer loop
     while k < s over the sequences, k: usize from 0, decreases s - k.
  2. Outer invariants. The `requires` are not known inside a loop, so restate them:
       packed(cu@), s == cu.len() - 1, k <= s       restated, and the range of k
       pos.len() == cu[k as int]                     sequence k's ids start at index cu[k]
       sequences 0..k are done: forall|k2: int, j: int| with trigger in_seg(cu@, k2, j)
         and 0 <= k2 < k, whose body is two conjuncts on two lines:
           j < pos.len() &&                          the index bound, so push keeps pos[j]    R4
           pos[j] == …                               the postcondition's formula
  3. Body: let start = cu[k]; let end = cu[k + 1]; then fire packed's forall at k (one assert
     on a seq_len term), so start <= end is known before the inner loop.                   R1
  4. Inner loop: let mut i = start; while i < end, decreases end - i, body pos.push(i - start)
     and i = i + 1. Invariants:
       start <= i <= end                             so i - start cannot underflow            R2
       pos.len() == i
       step 2's forall over the finished sequences, restated as it is                         R3
       sequence k so far: forall|j: int| start <= j < i ==> pos[j] == …
  5. After the inner loop, k = k + 1. At i == end, step 4's last two invariants are step 2's
     forall for k + 1, and after the outer loop the outer invariants at k == s are the
     postconditions. Nothing more to add. W1 has this loop shape and its length facts, but
     not the two foralls.                                                                     W1
  Checkpoints. Without the step-3 assert: "invariant not satisfied before loop" on
  start <= i <= end. Without start <= i <= end: "possible arithmetic underflow/overflow" on
  i - start, with ✘ 0 <= i - start (and "invariant not satisfied at end of loop body" on
  pos.len() == cu[k as int]). Without the inner copy of the step-2 forall: "invariant not
  satisfied at end of loop body" on the outer forall. With the conjunct j < pos.len() deleted
  from the inner copy (or from both copies): "invariant not satisfied at end of loop body" on
  the inner copy. Without packed(cu@) in the outer invariant: "assertion failed" on step 3.
*/
// BEGIN SPEC
spec fn in_seg(cu: Seq<u32>, k: int, i: int) -> bool {
    cu[k] <= i < cu[k + 1]
}

spec fn seq_len(cu: Seq<u32>, k: int) -> int {
    cu[k + 1] - cu[k]
}

spec fn packed(cu: Seq<u32>) -> bool {
    &&& cu.len() >= 2
    &&& cu[0] == 0
    &&& forall|k: int| 0 <= k < cu.len() - 1 ==> #[trigger] seq_len(cu, k) >= 1
}

fn position_ids(cu: &Vec<u32>) -> (pos: Vec<u32>)
    requires
        packed(cu@),
    ensures
        pos.len() == cu@.last(),
        forall|k: int, i: int| 0 <= k < cu.len() - 1 && #[trigger] in_seg(cu@, k, i) ==> pos[i] == i - cu[k],
// END SPEC
{
    let mut pos: Vec<u32> = Vec::new();
    let s = cu.len() - 1;
    let mut k: usize = 0;
    while k < s
        invariant
            packed(cu@),
            s == cu.len() - 1,
            k <= s,
            pos.len() == cu[k as int],
            forall|k2: int, j: int| 0 <= k2 < k && #[trigger] in_seg(cu@, k2, j) ==>
                j < pos.len() &&  // WHY: push keeps pos[j] only for j below the old length
                pos[j] == j - cu[k2],
        decreases s - k,
    {
        let start = cu[k];
        let end = cu[k + 1];
        assert(seq_len(cu@, k as int) >= 1);  // WHY: packed's forall fires only on a seq_len term
        let mut i = start;
        while i < end
            invariant
                start <= i <= end,
                pos.len() == i,
                // WHY: the inner loop changes pos, so it forgets the outer facts about pos
                forall|k2: int, j: int| 0 <= k2 < k && #[trigger] in_seg(cu@, k2, j) ==>
                    j < pos.len() &&
                    pos[j] == j - cu[k2],
                forall|j: int| start <= j < i ==> pos[j] == j - start,
            decreases end - i,
        {
            pos.push(i - start);
            i = i + 1;
        }
        k = k + 1;
    }
    pos
}

// cu[a] <= cu[b] for a <= b. packed says it only for neighbours, so this needs induction.
proof fn lemma_cu_le(cu: Seq<u32>, a: int, b: int)
    requires
        packed(cu),
        0 <= a <= b < cu.len(),
    ensures
        cu[a] <= cu[b],
    decreases b - a,
{
    if a < b {
        lemma_cu_le(cu, a, b - 1);
        assert(seq_len(cu, b - 1) >= 1);
    }
}

/* SKELETON · mask_from_positions
  1. Outside the spec, write a helper lemma that lifts packed's neighbour fact to any two
     indices: for 0 <= a <= b < cu.len(), cu[a] <= cu[b]. Make it a recursive proof fn with
     decreases b - a. When a < b, call it on (a, b - 1) and fire packed's forall at b - 1.  R5, R1
  2. The ==> direction needs no proof text: k is a witness for same_seq, and the verifier finds
     it because the requires already contain the trigger term in_seg(cu, k, i).
  3. The <== direction: if j <= i && same_seq(cu, i, j) { … }. Name a witness k2 with
     let k2 = choose|k2: int| … (the same condition as same_seq's exists).                    R6
     Then show k2 == k. Split on k2 < k and on k < k2. In each case one helper call puts i in
     two sequences that cannot overlap, which is a contradiction. Working out the two
     indices for each call is your part.                                                       R6
  Checkpoints. Without one of the two helper calls (either one, or both): "postcondition not
  satisfied" on the ensures, with ✘ old(i) - old(j) <= old(p) under the <== branch. The tree
  also marks old(j) <= old(i) ✘ and same_seq(…) ✘ under the ==> branch; those marks are
  spurious (step 2 holds), so read the <== branch. With the choose and the helper calls
  moved outside the if (the choose alone may move): "precondition not satisfied" on each
  call, with the note "cannot prove that there exists values that satisfy the condition of
  the choose expression". Without the recursive call in the helper, or without its assert:
  "postcondition not satisfied" on cu[a] <= cu[b].
*/
// BEGIN SPEC
spec fn same_seq(cu: Seq<u32>, i: int, j: int) -> bool {
    exists|k: int| 0 <= k < cu.len() - 1 && #[trigger] in_seg(cu, k, i) && in_seg(cu, k, j)
}

proof fn mask_from_positions(cu: Seq<u32>, k: int, i: int, p: int, j: int)
    requires
        packed(cu),
        0 <= k < cu.len() - 1,
        in_seg(cu, k, i),
        p == i - cu[k],
    ensures
        (j <= i && i - j <= p) <==> (j <= i && same_seq(cu, i, j)),
// END SPEC
{
    if j <= i && same_seq(cu, i, j) {
        let k2 = choose|k2: int| 0 <= k2 < cu.len() - 1 && #[trigger] in_seg(cu, k2, i) && in_seg(cu, k2, j);
        if k2 < k {
            lemma_cu_le(cu, k2 + 1, k);  // WHY: i < cu[k2 + 1] <= cu[k] <= i, impossible
        } else if k < k2 {
            lemma_cu_le(cu, k + 1, k2);  // WHY: i < cu[k + 1] <= cu[k2] <= i, impossible
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. position_ids has W1's loops and length facts. Add the per-sequence foralls: one over the
    finished sequences with its index bound (R4), restated inside (R3), and one over sequence
    k's entries so far. The pushed value is a u32 subtraction that needs R2.
    mask_from_positions comes down to "token i lies in only one sequence". That needs R5's
    induction to compare cu at indices that are not neighbours, and R6's choose to name the
    other sequence.
H2. Outer invariant: packed(cu@) restated, pos.len() == cu[k], and a forall over the finished
    sequences that keeps j < pos.len() (R4). Inner invariant: start <= i <= end (R2), pos.len() == i,
    the outer forall restated (R3), and the entries of sequence k so far. Before the inner loop,
    assert(seq_len(cu@, k as int) >= 1) (R1). For the lemma, write lemma_cu_le(cu, a, b) ensuring
    cu[a] <= cu[b] (R5), then choose k2 and rule out k2 < k and k < k2 with one call each (R6).
H3. outer: forall|k2: int, j: int| 0 <= k2 < k && #[trigger] in_seg(cu@, k2, j) ==>
               j < pos.len() && pos[j] == j - cu[k2],
    inner: forall|j: int| start <= j < i ==> pos[j] == j - start,  (plus the outer forall)
    lemma: let k2 = choose|k2: int| 0 <= k2 < cu.len() - 1 && #[trigger] in_seg(cu, k2, i)
                                     && in_seg(cu, k2, j);
           if k2 < k { lemma_cu_le(cu, k2 + 1, k); } else if k < k2 { lemma_cu_le(cu, k + 1, k2); }
*/
