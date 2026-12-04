// M195 | FCFS admission under token and block budgets | 10-15 min | two recursive prefix sums, return inside a for loop, maximality postcondition, budget invariant as overflow bound, blocks() reuse
// GOAL
//   vLLM's scheduler admits waiting requests first-come first-served (FCFS). Request i of the
//   waiting queue has a prompt of lens[i] tokens. One scheduler step may run at most budget
//   prompt tokens (max_num_batched_tokens). The KV cache (the attention keys and values of every
//   token) is stored in blocks of B = 16 token slots, free_blocks of them are free, and a prompt
//   of len tokens needs blocks(len) = (len + 15) / 16 of them (E126).
//   admit_prefix returns k: it admits the first k requests of the queue. Their prompts fit both
//   budgets, sum(lens[0..k)) <= budget and sum_blocks(lens[0..k)) <= free_blocks, where sum adds
//   the lengths and sum_blocks adds blocks(len) per request. And admission stops only for a reason:
//   k is the whole queue, or admitting request k too would break a budget. FCFS never skips a
//   request that does not fit yet to admit a later one (head-of-line blocking), and k is a
//   prefix length, so the spec cannot express a skip.
//   Model: vLLM's FCFS prefill admission (V0 scheduler, _schedule_prefills) with only its token
//   budget and the block manager's free-block check: no watermark, no max_num_seqs, no chunked
//   prefill, no preemption, and no ignored requests (vLLM drops a prompt that can never fit,
//   longer than prompt_limit or AllocStatus.NEVER, and goes on to the next one). One scheduler
//   step, one thread.
//
// GUIDE
//   Entries R1–R3 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · admit_prefix
  1. Two running totals, both u64 and starting at 0: toks, the prompt tokens admitted so far,
     and blks, the KV blocks they need. One loop: for i in 0..lens.len().                    R2
  2. Invariants, one pair per budget. W1 has the pair for its one cap; write the other pair
     yourself from the second budget's spec fn:
       toks is sum of the admitted prefix:  toks == sum(lens@.subrange(0, i as int))          W1
       toks <= budget   the second postcondition, kept; it is also the overflow bound      R3
       the same two for blks, with sum_blocks and free_blocks                         R3, W1
  3. First line of the body: unfold both sums one request with ONE =~= assert. The exit test
     below is about the prefix lens[0..i+1), so the early return needs the unfolded sums, not
     only the next pass of the loop: the assert goes before the return.                  R1, W1
  4. The request's block count, in E126's exec form (no proof text: / and % by a literal):
       let q = len / 16;  let need = if len % 16 == 0 { q } else { q + 1 };
  5. The candidate totals t = toks + len as u64 and b = blks + need as u64. If either is over
     its budget, return i: request i does not fit, and the invariants plus the test give every
     postcondition there. Otherwise keep t and b as the new totals.                       R2
  6. After the loop: return lens.len(). The invariants at i = lens.len() are the
     postconditions, with the first disjunct of the last one.
  Checkpoints. Without the step-3 assert: "postcondition not satisfied" on the last ensures at
  `return i` (✘ sum_blocks(old(lens).view().subrange(0, k + 1)) > old(free_blocks)), and
  "invariant not satisfied at end of loop body" on the toks invariant. With the assert moved
  below the early return: only the "postcondition not satisfied" at `return i`. Without
  toks <= budget: "possible arithmetic underflow/overflow" on toks + len as u64
  (✘ toks + clip(u64, len) < 18446744073709551616) and "postcondition not satisfied" on the
  sum ensures, at both exits. With need = q (no round-up): "invariant not satisfied at end of
  loop body" on the blks invariant.
*/
// BEGIN SPEC
spec fn blocks(len: int) -> int {
    (len + 15) / 16
}

spec fn sum(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

spec fn sum_blocks(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum_blocks(s.drop_last()) + blocks(s.last() as int) }
}

fn admit_prefix(lens: &Vec<u32>, budget: u32, free_blocks: u32) -> (k: usize)
    ensures
        k <= lens.len(),
        sum(lens@.subrange(0, k as int)) <= budget,
        sum_blocks(lens@.subrange(0, k as int)) <= free_blocks,
        k == lens.len()
            || sum(lens@.subrange(0, k + 1)) > budget
            || sum_blocks(lens@.subrange(0, k + 1)) > free_blocks,
// END SPEC
{
    let mut toks: u64 = 0;
    let mut blks: u64 = 0;
    for i in 0..lens.len()
        invariant
            toks == sum(lens@.subrange(0, i as int)),
            blks == sum_blocks(lens@.subrange(0, i as int)),
            // WHY: the budget bounds are also the overflow bounds of the two `+` below.
            toks <= budget,
            blks <= free_blocks,
    {
        // WHY: before the early return, which needs sum and sum_blocks of lens[0..i+1) too.
        assert(lens@.subrange(0, i + 1).drop_last() =~= lens@.subrange(0, i as int));
        let len = lens[i];
        let q = len / 16;
        let need = if len % 16 == 0 { q } else { q + 1 };
        let t = toks + len as u64;
        let b = blks + need as u64;
        if t > budget as u64 || b > free_blocks as u64 {
            return i;
        }
        toks = t;
        blks = b;
    }
    lens.len()
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. This is W1 with two caps instead of one: two running totals, each kept equal to its spec fn
    on the admitted prefix and at most its budget. Test the next request against both budgets
    before admitting it, and return its index when it does not fit (R2).
H2. Invariants: toks equals sum of the prefix lens[0..i), blks equals sum_blocks of it, and each
    is at most its budget (R3: that bound also rules out the overflow of the next `+`). The body
    starts with the unfold assert (R1), which serves both sums; then the E126 block count, the
    two candidate totals, and one early return (R2) when either total is over its budget.
H3. let mut toks: u64 = 0; let mut blks: u64 = 0;
    for i in 0..lens.len()
        invariant
            toks == sum(lens@.subrange(0, i as int)),
            blks == sum_blocks(lens@.subrange(0, i as int)),
            toks <= budget,
            blks <= free_blocks,
    { assert(lens@.subrange(0, i + 1).drop_last() =~= lens@.subrange(0, i as int)); … }
    lens.len()
*/
