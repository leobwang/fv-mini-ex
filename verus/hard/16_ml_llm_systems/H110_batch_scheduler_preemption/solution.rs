// H110 | Continuous batching with preemption | 1.5-2 h | Vec<struct> queues (set, pop, insert, remove, push), learner-proved struct invariant across &mut self helpers, conservation over a drop_last sum with an update lemma, no_duplicates through multisets, map_values extensionality, ghost snapshots and a ghost counter, loop with break and ensures, two maximality postconditions, milestones
// GOAL
//   One step of vLLM's continuous-batching scheduler. A request (struct Req) has an id and len,
//   the number of its tokens whose KV cache (attention keys and values) the step keeps on the
//   GPU. The cache has 16 blocks of B = 16 token slots, and a request of len tokens holds
//   blocks(len) = (len + 15) / 16 of them (E126). Sched has the waiting queue, the running batch
//   (oldest first) and free_blocks. Over a Seq<Req>, used(s) adds blocks(len), tokens(s) adds len,
//   and ids(s) lists the ids. well_formed (frozen): free_blocks + used(running) == 16 (no block is
//   lost), every len is in 1 ..= 256 (max_model_len = 256, the whole cache: vLLM refuses to
//   start when max_model_len tokens do not fit the KV cache, so any one request fits an empty
//   cache), and no id appears twice in waiting ++ running.
//   step(budget) does what vLLM's Scheduler.schedule does under FCFS (first come, first served):
//   1. Decode: each running request, oldest first, gets one more token (len + 1). One whose
//      len % 16 == 0 needs a new block first. If none is free, the newest running request is
//      preempted by recompute: it leaves running, its blocks become free, and it goes to the
//      front of waiting with its len, to be prefilled again later. If the newest one is the
//      request itself, it is preempted and the phase ends.
//   2. Admit, only if nothing was preempted: move requests from the front of waiting to the back
//      of running while the head fits, that is, its len (its whole prompt, prefilled in this step)
//      fits what is left of the token budget (budget, vLLM's max_num_scheduled_tokens) and
//      blocks(len) <= free_blocks.
//   scheduled is the step's token count: one per decoded request plus the len of each admitted
//   one. The ensures pin the result; n is the old running.len(). Requests that stay running keep
//   their order and grew by one token. After a preemption (running.len() < n), running is the
//   old prefix of length m = running.len() that stayed, waiting is the preempted tail (in order)
//   followed by the old waiting, scheduled == m, and the last request preempted (now waiting[0])
//   could not have stayed: growing it needs blocks(len + 1) blocks, more than are free.
//   Otherwise running gained the first a old waiting requests (a = running.len() - n), waiting
//   lost them, scheduled == n + their tokens, and the new head (if any) does not fit.
//   Model: vLLM V1's Scheduler.schedule with the FCFS policy and recompute preemption
//   (running.pop() then waiting.prepend_request; no waiting request is admitted in a step that
//   preempted). Whole-prompt prefills only (no chunked prefill), no prefix caching, no
//   max_num_seqs, no watermark. The requires say every running request's decode token fits the
//   budget and none is at the context limit max_model_len = 256 (those have finished). One
//   scheduler step, one thread.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1, W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries and the MILESTONE helpers
//   are used.

use vstd::prelude::*;
use vstd::seq_lib::lemma_seq_union_to_multiset_commutative;

verus! {

// BEGIN SPEC
spec fn blocks(len: int) -> int {
    (len + 15) / 16
}

struct Req {
    id: u32,
    len: u32,
}

spec fn used(s: Seq<Req>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { used(s.drop_last()) + blocks(s.last().len as int) }
}

spec fn tokens(s: Seq<Req>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { tokens(s.drop_last()) + s.last().len }
}

spec fn ids(s: Seq<Req>) -> Seq<u32> {
    s.map_values(|r: Req| r.id)
}

struct Sched {
    waiting: Vec<Req>,
    running: Vec<Req>,
    free_blocks: u32,
}

impl Sched {
    spec fn well_formed(&self) -> bool {
        &&& self.free_blocks + used(self.running@) == 16
        &&& forall|j: int| 0 <= j < self.waiting.len() ==> 1 <= #[trigger] self.waiting[j].len <= 256
        &&& forall|j: int| 0 <= j < self.running.len() ==> 1 <= #[trigger] self.running[j].len <= 256
        &&& ids(self.waiting@ + self.running@).no_duplicates()
    }
// END SPEC

    /* SKELETON · step
      Prove the MILESTONE helpers first: the three lemmas below the impl, then preempt_newest
      and admit_waiting below step. step itself is then one loop and two calls.
      1. lemma_used_nonneg and lemma_used_update: inductions on s.len() that peel the last
         element. The update lemma splits on whether i is the last index, with one =~= per case,
         and calls itself on s.drop_last() in the other case.                             R1, R2
      2. lemma_swap_no_dup: to multisets, swap the two halves there, and back.            R4, R5
      3. preempt_newest: ghost copies of both lists, pop the newest request r, call
         lemma_used_nonneg on what is left (or free_blocks + need may overflow), add r's block
         count (E126's exec form) to free_blocks, and insert r at index 0 of waiting. The ids of
         waiting ++ running were rest ++ [r.id] and are now [r.id] ++ rest, where rest is the ids
         of the old waiting ++ the new running: name both with =~=, then lemma_swap_no_dup.
         W1 is the same move in the other direction.                                 R2, R3, W1
      4. admit_waiting: M195's loop as a `loop` with a break per stop reason (waiting empty; the
         head's len over budget - scheduled, or its block count over free_blocks). A ghost
         counter a of admitted requests. The invariant: well_formed, running is the old running
         followed by the first a of the old waiting, waiting is the rest of it, scheduled is
         start + their tokens, and scheduled <= budget. The loop's ensures repeats it and adds
         the stop reason. Body: W1's move (remove(0), push), free_blocks -= need,
         scheduled += len, the two unfolding =~= (used of running, tokens of the prefix a + 1),
         W1's ids steps, then a = a + 1.                                                  R7, W1
      5. step: ghost copies r0, w0 and n = running.len(). Decode loop: while i <
         self.running.len(), decreases self.running.len() - i. Body: read entry i's id and len;
         if len % 16 == 0 and free_blocks == 0, call preempt_newest. Then, only if
         i < self.running.len() still (entry i was not itself preempted): take a block if
         len % 16 == 0, call lemma_used_update on the list before the change, set entry i to
         the grown request, assert with =~= that ids of waiting ++ running did not change, and
         i = i + 1.                                                               R1, R3, R6, W2
      6. The decode invariants, by role:
           self.well_formed()
           i <= self.running.len() <= n, n == r0.len()     preempting moves the bound down
           grown prefix: for j < i, entry j has r0[j]'s id and len r0[j].len + 1
           untouched rest: for i <= j < self.running.len(), entry j == r0[j], and its len is
             < 256 (the requires restated where the next + 1 reads it)                       W2
           where the preempted went: waiting is r0 from self.running.len() to n, then w0
           minimality: once self.running.len() < n, free_blocks is less than what keeping the
             last preempted request, r0[self.running.len()], and growing it by one token would
             need. Work out the formula: preempting request m frees blocks(r0[m].len), and one
             block is taken right after, unless m was the request itself.
      7. After the loop: if self.running.len() < n, return it as u32; the invariants give the
         preemption case of the ensures. Otherwise return admit_waiting(budget, n as u32).
      Checkpoints. In step, without the lemma_used_update call, without the ids =~= after the
      set, or without the len < 256 invariant: "invariant not satisfied at end of loop body" on
      self.well_formed(). Without the minimality invariant: "postcondition not satisfied" on the
      preemption clause (✘ ….free_blocks < blocks(….waiting.view().index(0).len + 1)); with its
      formula missing the + 1: "invariant not satisfied at end of loop body" on it. With the
      grown prefix's forall carrying #[trigger] on its .id term: the same, on that forall.
      Without the i < self.running.len() test: "precondition not satisfied" on the lemma call
      and on the set. In preempt_newest, without lemma_used_nonneg: "possible arithmetic
      underflow/overflow" on free_blocks + need (✘ ….free_blocks + need < 4294967296); without
      the first ids =~=: "precondition not satisfied" on the lemma_swap_no_dup call; without
      the second, or without the call: "postcondition not satisfied" on
      final(self).well_formed() (✘ ids(…).no_duplicates()). In admit_waiting, without the used
      unfold: "invariant not satisfied at end of loop body" on self.well_formed(); without the
      tokens unfold: the same on the scheduled invariant; without a = a + 1: the same on the
      running and waiting invariants; without the stop reason in the loop's ensures:
      "postcondition not satisfied" (✘ blocks(…) > ….free_blocks). In the lemmas, without any
      step: "postcondition not satisfied", except lemma_swap_no_dup's first two calls, whose
      absence gives "precondition not satisfied" on the third.
    */
    // BEGIN SPEC
    fn step(&mut self, budget: u32) -> (scheduled: u32)
        requires
            old(self).well_formed(),
            old(self).running.len() <= budget,
            forall|j: int| 0 <= j < old(self).running.len() ==> old(self).running[j].len < 256,
        ensures
            final(self).well_formed(),
            scheduled <= budget,
            forall|j: int| 0 <= j < old(self).running.len() && j < final(self).running.len() ==>
                final(self).running[j].id == old(self).running[j].id
                && final(self).running[j].len == old(self).running[j].len + 1,
            final(self).running.len() < old(self).running.len() ==> {
                let m = final(self).running.len() as int;
                &&& final(self).waiting@ == old(self).running@.subrange(m, old(self).running.len() as int) + old(self).waiting@
                &&& scheduled == m
                &&& final(self).free_blocks < blocks(final(self).waiting[0].len + 1)
            },
            final(self).running.len() >= old(self).running.len() ==> {
                let n = old(self).running.len() as int;
                let a = final(self).running.len() - n;
                &&& a <= old(self).waiting.len()
                &&& final(self).running@.subrange(n, final(self).running.len() as int) == old(self).waiting@.subrange(0, a)
                &&& final(self).waiting@ == old(self).waiting@.subrange(a, old(self).waiting.len() as int)
                &&& scheduled == n + tokens(old(self).waiting@.subrange(0, a))
                &&& final(self).waiting.len() == 0 || final(self).waiting[0].len > budget - scheduled
                    || blocks(final(self).waiting[0].len as int) > final(self).free_blocks
            },
    // END SPEC
    {
        let ghost r0 = self.running@;
        let ghost w0 = self.waiting@;
        let n = self.running.len();
        let mut i: usize = 0;
        while i < self.running.len()
            invariant
                self.well_formed(),
                i <= self.running.len() <= n,
                n == r0.len(),
                forall|j: int| 0 <= j < i ==> self.running[j].id == r0[j].id && self.running[j].len == r0[j].len + 1,
                forall|j: int| i <= j < self.running.len() ==> self.running[j] == r0[j],
                // WHY: the requires' bound, restated: the grown entry's len + 1 must stay <= 256.
                forall|j: int| i <= j < self.running.len() ==> self.running[j].len < 256,
                self.waiting@ == r0.subrange(self.running.len() as int, n as int) + w0,
                // WHY: the last preempted request, r0[running.len()], could not have stayed.
                self.running.len() < n ==> self.free_blocks < blocks(r0[self.running.len() as int].len + 1),
            decreases self.running.len() - i,
        {
            let rid = self.running[i].id;
            let rlen = self.running[i].len;
            if rlen % 16 == 0 && self.free_blocks == 0 {
                self.preempt_newest();
            }
            if i < self.running.len() {
                if rlen % 16 == 0 {
                    self.free_blocks = self.free_blocks - 1;
                }
                let ghost before = self.running@;
                let g = Req { id: rid, len: rlen + 1 };
                proof { lemma_used_update(before, i as int, g); }
                self.running.set(i, g);
                // WHY: wf is about ids(waiting ++ running); the new entry has the same id.
                assert(ids(self.waiting@ + self.running@) =~= ids(self.waiting@ + before));
                i = i + 1;
            }
        }
        if self.running.len() < n {
            return self.running.len() as u32;
        }
        self.admit_waiting(budget, n as u32)
    }

    // MILESTONE (optional: change or delete)
    // Preempt the newest running request by recompute (vLLM: self.running.pop(), its blocks
    // freed, then self.waiting.prepend_request).
    fn preempt_newest(&mut self)
        requires
            old(self).well_formed(),
            old(self).running.len() > 0,
        ensures
            final(self).well_formed(),
            final(self).running@ == old(self).running@.drop_last(),
            final(self).waiting@ == seq![old(self).running@.last()] + old(self).waiting@,
            final(self).free_blocks == old(self).free_blocks + blocks(old(self).running@.last().len as int),
    {
        let ghost w0 = self.waiting@;
        let ghost r0 = self.running@;
        let r = self.running.pop().unwrap();
        // WHY: free_blocks == 16 - used(rest) - blocks(len); without used(rest) >= 0 the + may overflow.
        proof { lemma_used_nonneg(self.running@); }
        let q = r.len / 16;
        let need = if r.len % 16 == 0 { q } else { q + 1 };
        self.free_blocks = self.free_blocks + need;
        self.waiting.insert(0, r);
        assert(ids(w0 + r0) =~= ids(w0 + self.running@) + seq![r.id]);
        assert(ids(self.waiting@ + self.running@) =~= seq![r.id] + ids(w0 + self.running@));
        proof { lemma_swap_no_dup(ids(w0 + self.running@), seq![r.id]); }
    }

    // MILESTONE (optional: change or delete)
    // Phase 2, FCFS admission: M195's loop, moving each admitted request from waiting to running.
    fn admit_waiting(&mut self, budget: u32, start: u32) -> (scheduled: u32)
        requires
            old(self).well_formed(),
            start <= budget,
        ensures
            final(self).well_formed(),
            scheduled <= budget,
            ({
                let n = old(self).running.len() as int;
                let a = final(self).running.len() - n;
                &&& 0 <= a <= old(self).waiting.len()
                &&& final(self).running@ == old(self).running@ + old(self).waiting@.subrange(0, a)
                &&& final(self).waiting@ == old(self).waiting@.subrange(a, old(self).waiting.len() as int)
                &&& scheduled == start + tokens(old(self).waiting@.subrange(0, a))
                &&& final(self).waiting.len() == 0 || final(self).waiting[0].len > budget - scheduled
                    || blocks(final(self).waiting[0].len as int) > final(self).free_blocks
            }),
    {
        let ghost r1 = self.running@;
        let ghost w0 = self.waiting@;
        let mut scheduled: u32 = start;
        let ghost mut a: int = 0;
        loop
            invariant
                self.well_formed(),
                0 <= a <= w0.len(),
                self.running@ == r1 + w0.subrange(0, a),
                self.waiting@ == w0.subrange(a, w0.len() as int),
                scheduled == start + tokens(w0.subrange(0, a)),
                scheduled <= budget,
            ensures
                self.well_formed(),
                0 <= a <= w0.len(),
                self.running@ == r1 + w0.subrange(0, a),
                self.waiting@ == w0.subrange(a, w0.len() as int),
                scheduled == start + tokens(w0.subrange(0, a)),
                scheduled <= budget,
                self.waiting.len() == 0 || self.waiting[0].len > budget - scheduled
                    || blocks(self.waiting[0].len as int) > self.free_blocks,
            decreases self.waiting.len(),
        {
            if self.waiting.len() == 0 {
                break;
            }
            let hlen = self.waiting[0].len;
            let q = hlen / 16;
            let need = if hlen % 16 == 0 { q } else { q + 1 };
            if hlen > budget - scheduled || need > self.free_blocks {
                break;
            }
            let ghost wb = self.waiting@;
            let ghost rb = self.running@;
            let h = self.waiting.remove(0);
            self.running.push(h);
            self.free_blocks = self.free_blocks - need;
            scheduled = scheduled + hlen;
            // WHY: unfold used on running and tokens on the admitted prefix, one element each.
            assert(self.running@.drop_last() =~= rb);
            assert(w0.subrange(0, a + 1).drop_last() =~= w0.subrange(0, a));
            assert(ids(wb + rb) =~= seq![h.id] + ids(self.waiting@ + rb));
            assert(ids(self.waiting@ + self.running@) =~= ids(self.waiting@ + rb) + seq![h.id]);
            proof {
                lemma_swap_no_dup(seq![h.id], ids(self.waiting@ + rb));
                a = a + 1;
            }
        }
        scheduled
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_used_nonneg(s: Seq<Req>)
    ensures
        used(s) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_used_nonneg(s.drop_last());
    }
}

// MILESTONE (optional: change or delete)
// Changing one entry changes used by the difference of the two block counts.
proof fn lemma_used_update(s: Seq<Req>, i: int, r: Req)
    requires
        0 <= i < s.len(),
    ensures
        used(s.update(i, r)) == used(s) - blocks(s[i].len as int) + blocks(r.len as int),
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.update(i, r).drop_last() =~= s.drop_last());
    } else {
        assert(s.update(i, r).drop_last() =~= s.drop_last().update(i, r));
        lemma_used_update(s.drop_last(), i, r);
    }
}

// MILESTONE (optional: change or delete)
// Swapping the two halves of a sequence keeps it free of duplicates.
proof fn lemma_swap_no_dup(a: Seq<u32>, b: Seq<u32>)
    requires
        (a + b).no_duplicates(),
    ensures
        (b + a).no_duplicates(),
{
    lemma_seq_union_to_multiset_commutative(a, b);
    (a + b).lemma_multiset_has_no_duplicates();
    (b + a).lemma_multiset_has_no_duplicates_conv();
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Work bottom-up. The two used lemmas are R1 and R2 with blocks in place of pages, and
    lemma_swap_no_dup is R5 then R4. preempt_newest is W1's move run backwards (pop from
    running, insert at the front of waiting). admit_waiting is M195's loop written as R7's
    `loop` with W1's move in its body. step's decode loop is W2's loop plus the preemption.
H2. Decode invariants: well_formed; i <= running.len() <= n == r0.len(); entries before i grown
    (id kept, len + 1); entries from i on equal to r0's and below 256; waiting ==
    r0.subrange(running.len(), n) + w0; and the minimality fact about free_blocks. In the body,
    lemma_used_update before the set and the ids =~= after it (R1, R3). admit_waiting: a ghost
    a with running == r1 + w0.subrange(0, a), waiting == w0.subrange(a, w0.len()) and
    scheduled == start + tokens(w0.subrange(0, a)); each move needs the two unfolding =~=
    asserts, W1's two ids =~= asserts and lemma_swap_no_dup.
H3. The minimality invariant:
      self.running.len() < n ==> self.free_blocks < blocks(r0[self.running.len() as int].len + 1)
    lemma_used_update: if i == s.len() - 1 { assert(s.update(i, r).drop_last() =~= s.drop_last()); }
      else { assert(s.update(i, r).drop_last() =~= s.drop_last().update(i, r));
             lemma_used_update(s.drop_last(), i, r); }
    lemma_swap_no_dup: lemma_seq_union_to_multiset_commutative(a, b);
      (a + b).lemma_multiset_has_no_duplicates(); (b + a).lemma_multiset_has_no_duplicates_conv();
    preempt_newest, after the pop: proof { lemma_used_nonneg(self.running@); }; after insert(0, r):
      assert(ids(w0 + r0) =~= ids(w0 + self.running@) + seq![r.id]);
      assert(ids(self.waiting@ + self.running@) =~= seq![r.id] + ids(w0 + self.running@));
      proof { lemma_swap_no_dup(ids(w0 + self.running@), seq![r.id]); }
    step's loop body after the preemption test:
      if i < self.running.len() { if rlen % 16 == 0 { self.free_blocks = self.free_blocks - 1; }
        let ghost before = self.running@; let g = Req { id: rid, len: rlen + 1 };
        proof { lemma_used_update(before, i as int, g); } self.running.set(i, g);
        assert(ids(self.waiting@ + self.running@) =~= ids(self.waiting@ + before)); i = i + 1; }
*/
