// M202 | MoE expert capacity slots | 20 min | vec![0; n] counters, count spec over prefixes, if/else push with a drop sentinel, induction on a prefix length
// GOAL
//   A mixture-of-experts (MoE) layer sends every token of a batch to one of ne expert networks
//   (Switch Transformer top-1 routing): e[t] < ne is the expert the router picked for token t.
//   Each expert has a buffer of c slots for the batch, its capacity c. Tokens claim their expert's
//   slots in batch order, so token t gets slot rank(e, t), the number of earlier tokens t' < t with
//   e[t'] == e[t], if that is below c; otherwise it is dropped and gets DROP = u32::MAX (a dropped
//   token skips the layer through the residual connection). count(s, x) is how many entries of s
//   equal x, and rank(e, t) = count(e[..t], e[t]), with e[..t] = e@.subrange(0, t).
//   1. assign computes every token's slot in one pass.
//   2. rank_strictly_increases: if t1 < t2 and e[t1] == e[t2], then rank(e, t1) < rank(e, t2).
//      So two kept tokens of one expert never share a slot of its buffer.
//   Model: one batch with the router's choices already made, one thread. Bounds: at most 2^16
//   tokens, so every per-expert counter fits in a u32. ne <= 256 experts and c >= 1 are the usual
//   sizes; the proof does not use them.
//
// GUIDE
//   Entries R1–R4 and worked combinations W1, W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function and the lemma below each have a SKELETON: the order in which those entries are
//   used.

use vstd::prelude::*;

verus! {

/* SKELETON · assign
  1. One counter per expert, as M124's buckets: counts = vec![0u32; ne as usize]; and the result
     slot = Vec::new(). One loop: for t in 0..e.len().
  2. Invariants. Loop isolation drops the `requires`, so restate what the body uses:
       e.len() <= 65536 and every e[i] < ne      restated from `requires`              R3, W1
       counts.len() == ne                         every e[t] is a valid counter index        W1
       every counter x < ne holds the count of x in the scanned part e@.subrange(0, t as int)
         (M124's per-bucket invariant, with count)                                           W1
       every counter is at most t                 so `r + 1` fits in a u32                    R3
       slot.len() == t, and every entry pushed so far is right: the second postcondition with
         e.len() replaced by t                                                           R2, W1
  3. Body: unfold count one element on the prefix of length t + 1 (the drop_last =~= step).
     Then x = e[t] as usize and r = counts[x]. The counter invariant at x says r is
     count(e@.subrange(0, t), e[t]), which is rank(e@, t) by its definition.                R1
     Push r if r < c, else u32::MAX (R2); then counts.set(x, r + 1).                          R3
  Checkpoints. Without the drop_last step: "invariant not satisfied at end of loop body" on the
  counter invariant. Without the counter invariant: the same message on the pushed-entries
  invariant (r is no longer known to be rank(e@, t)). Without the bound by t, or without the
  restated e.len() <= 65536: "possible arithmetic underflow/overflow" on counts.set(x, r + 1),
  with ✘ r + 1 < 4294967296. Without the restated e[i] < ne, or without counts.len() == ne:
  "precondition not satisfied" on counts[x] and on counts.set. Without the pushed-entries
  invariant: "postcondition not satisfied" on the second ensures.
*/
// BEGIN SPEC
spec fn count(s: Seq<u32>, x: u32) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        count(s.drop_last(), x) + if s.last() == x { 1nat } else { 0nat }
    }
}

spec fn rank(e: Seq<u32>, t: int) -> nat {
    count(e.subrange(0, t), e[t])
}

fn assign(e: &Vec<u32>, ne: u32, c: u32) -> (slot: Vec<u32>)
    requires
        e.len() <= 65536,
        ne <= 256,
        c >= 1,
        forall|t: int| 0 <= t < e.len() ==> e[t] < ne,
    ensures
        slot.len() == e.len(),
        forall|t: int| 0 <= t < e.len() ==> if rank(e@, t) < c {
            slot[t] == rank(e@, t)
        } else {
            slot[t] == u32::MAX
        },
// END SPEC
{
    let mut counts: Vec<u32> = vec![0u32; ne as usize];
    let mut slot: Vec<u32> = Vec::new();
    for t in 0..e.len()
        invariant
            e.len() <= 65536,
            forall|i: int| 0 <= i < e.len() ==> e[i] < ne,
            counts.len() == ne,
            forall|x: int| 0 <= x < ne ==> counts[x] == count(e@.subrange(0, t as int), x as u32),
            // WHY: a counter grows by at most 1 per pass; with e.len() <= 65536 this makes r + 1 fit.
            forall|x: int| 0 <= x < ne ==> counts[x] <= t,
            slot.len() == t,
            forall|i: int| 0 <= i < t ==> if rank(e@, i) < c {
                slot[i] == rank(e@, i)
            } else {
                slot[i] == u32::MAX
            },
    {
        // WHY: count peels the last element; this lets it unfold on the prefix of length t + 1.
        assert(e@.subrange(0, t + 1).drop_last() =~= e@.subrange(0, t as int));
        let x = e[t] as usize;
        // WHY: the counter BEFORE the bump is count(e[..t], e[t]), which is rank(e@, t).
        let r = counts[x];
        if r < c {
            slot.push(r);
        } else {
            slot.push(u32::MAX);
        }
        counts.set(x, r + 1);
    }
    slot
}

proof fn lemma_count_grows(e: Seq<u32>, t1: int, k: int)
    requires
        0 <= t1 < k <= e.len(),
    ensures
        count(e.subrange(0, k), e[t1]) > count(e.subrange(0, t1), e[t1]),
    decreases k,
{
    // WHY: needed in both cases: at k == t1 + 1 it links e[..k] minus its last element to e[..t1].
    assert(e.subrange(0, k).drop_last() =~= e.subrange(0, k - 1));
    if k > t1 + 1 {
        lemma_count_grows(e, t1, k - 1);
    }
}

/* SKELETON · rank_strictly_increases
  1. rank(e, t1) and rank(e, t2) count the same value x = e[t1] == e[t2] on two prefixes, so the
     work is a helper proof fn about count, written outside the spec, with t1 fixed and the
     prefix length k moving: e[..k] holds more copies of e[t1] than e[..t1].
       proof fn lemma_count_grows(e: Seq<u32>, t1: int, k: int)
           requires 0 <= t1 < k <= e.len(),
           ensures count(e.subrange(0, k), e[t1]) > count(e.subrange(0, t1), e[t1]),
           decreases k,                                                                      R4
  2. The helper recurses on k (`decreases k`). Its body: the drop_last =~= step for the prefix of
     length k (one unfold of count), and, when k > t1 + 1, the call at k - 1. At k == t1 + 1 the
     unfold alone does it: the last element of e[..t1 + 1] is e[t1] itself.                  R4
  3. rank_strictly_increases: call the helper at k = t2. Its ensures, with e[t1] == e[t2], is
     the postcondition.                                                                       W2
  Checkpoints. Without the helper call: "postcondition not satisfied" on the ensures. Inside the
  helper, without the recursive call, without the drop_last step, or with the drop_last step
  only inside `if k > t1 + 1`: "postcondition not satisfied" on the helper's ensures.
*/
// BEGIN SPEC
proof fn rank_strictly_increases(e: Seq<u32>, t1: int, t2: int)
    requires
        0 <= t1 < t2 < e.len(),
        e[t1] == e[t2],
    ensures
        rank(e, t1) < rank(e, t2),
// END SPEC
{
    lemma_count_grows(e, t1, t2);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. assign is M124's histogram with two changes: before bumping the counter of e[t], push its
    old value (or u32::MAX past capacity), because that old value is rank(e@, t) (R1, R2); and
    the counters are u32, so they need the bound and the restated length (R3). The lemma is an
    induction on a prefix length, as in R4, called once as in W2.
H2. Invariants: the restated requires, counts.len() == ne, the per-counter count over the
    scanned prefix (W1), the per-counter bound by t (R3), slot.len() == t and the pushed-entries
    invariant (R2). Body: the drop_last =~= step first. For the lemma, a helper with t1 fixed and
    the prefix length k as the induction variable: R4's lemma with `parked(..)` replaced by
    "count grew".
H3. assign invariants (besides the restated requires and the lengths):
      forall|x: int| 0 <= x < ne ==> counts[x] == count(e@.subrange(0, t as int), x as u32),
      forall|x: int| 0 <= x < ne ==> counts[x] <= t,
      forall|i: int| 0 <= i < t ==> if rank(e@, i) < c { slot[i] == rank(e@, i) } else { slot[i] == u32::MAX },
    helper:
      proof fn lemma_count_grows(e: Seq<u32>, t1: int, k: int)
          requires 0 <= t1 < k <= e.len(),
          ensures count(e.subrange(0, k), e[t1]) > count(e.subrange(0, t1), e[t1]),
          decreases k,
      body: assert(e.subrange(0, k).drop_last() =~= e.subrange(0, k - 1));
            if k > t1 + 1 { lemma_count_grows(e, t1, k - 1); }
*/
