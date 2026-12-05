// H122 | Duplicate atomics answered from the responder cache | 1-1.5 h | exec struct with Ghost history fields, learner-written wf, recursive spec exec_all over a take prefix, ring of saved results indexed by psn % 4, FETCH_ADD via wrapping_add, CMP_SWAP compare, Vec::set on pairs, Option result with is/->
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC (reliable connected) transport only (verbs, the
//   operations software posts to the network adapter: RDMA WRITE, RDMA READ, SEND, 8-byte
//   atomics); this problem is the responder's handling of ATOMIC requests, retransmitted
//   duplicates included. Memory is a Vec<u64>, one 8-byte word per index. An AtomicOp is
//   FetchAdd { idx, addend }: store word + addend mod 2^64; or CmpSwap { idx, compare, swap }:
//   store swap only if the word equals compare. Both return the word as it was before (the
//   "original" value). target(op) is idx, and apply(m, op) is op's effect on a memory m.
//   The ghost Seq ops is the requester's whole stream: ops[j] is the request with PSN j (packet
//   sequence number; here an untruncated count from 0, so no 24-bit wrap). A retransmission
//   resends the same request, so handle requires op == ops[psn]. mem0 (ghost) is the starting
//   memory. exec_all(m0, s) applies the requests of s to m0 in order, and original(m0, ops, j)
//   is the word request j finds at its target in that one sequential run.
//   The responder r: Resp keeps mem; epsn, the expected PSN (requests 0 .. epsn - 1 have run);
//   and cache, 4 slots of (psn, original) pairs for its most recent atomics (the ibverbs QP
//   attribute max_dest_rd_atomic, QP = queue pair, one end of the connection; fixed at 4
//   here). handle(psn, op): if psn == epsn, run op, return Some(original(psn)), and epsn
//   becomes epsn + 1. If epsn - 4 <= psn < epsn, it is a duplicate: atomics are not
//   idempotent, so do NOT run it again; return Some(original(psn)) with mem and epsn unchanged.
//   Otherwise (psn > epsn: out of sequence; psn < epsn - 4: too old to answer) return None (a
//   NAK) with mem and epsn unchanged. Always mem@ == exec_all(mem0, ops.take(epsn)), and cache
//   keeps 4 entries. Write the body of wf (stub: true): the invariant new gives and handle keeps.
//   Then write new and handle.
//
// GUIDE
//   Entries R1–R8 and a worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   wf, new and handle below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
#[derive(Clone, Copy)]
enum AtomicOp {
    FetchAdd { idx: u64, addend: u64 },
    CmpSwap { idx: u64, compare: u64, swap: u64 },
}

spec fn target(op: AtomicOp) -> int {
    match op {
        AtomicOp::FetchAdd { idx, .. } => idx as int,
        AtomicOp::CmpSwap { idx, .. } => idx as int,
    }
}

spec fn apply(m: Seq<u64>, op: AtomicOp) -> Seq<u64> {
    match op {
        AtomicOp::FetchAdd { idx, addend } =>
            m.update(idx as int, ((m[idx as int] + addend) % 0x1_0000_0000_0000_0000) as u64),
        AtomicOp::CmpSwap { idx, compare, swap } =>
            if m[idx as int] == compare { m.update(idx as int, swap) } else { m },
    }
}

spec fn exec_all(m0: Seq<u64>, s: Seq<AtomicOp>) -> Seq<u64>
    decreases s.len(),
{
    if s.len() == 0 { m0 } else { apply(exec_all(m0, s.drop_last()), s.last()) }
}

spec fn original(m0: Seq<u64>, ops: Seq<AtomicOp>, j: int) -> u64 {
    exec_all(m0, ops.take(j))[target(ops[j])]
}
// END SPEC

// BEGIN SPEC
struct Resp {
    mem: Vec<u64>,
    epsn: u64,
    cache: Vec<(u64, u64)>,
    ops: Ghost<Seq<AtomicOp>>,
    mem0: Ghost<Seq<u64>>,
}
// END SPEC

impl Resp {
    /* SKELETON · wf
      wf is all that handle knows about the fields when it starts (R6), so it must carry
      everything handle needs. One `&&&` conjunct per role:
        a. what new's requires promised about the ghost stream, restated: the length bound, and
           every request's target inside mem0. Nothing else carries these into handle, and the
           ghost fields never change.                                                         R6
        b. the shapes: mem is as long as mem0, and cache has its 4 slots.                     R6
        c. the memory: mem@ is the sequential run of the first epsn requests, the frozen
           ensures' formula over self's fields.                                            R4
        d. the ring: for each of the last 4 PSNs that have run (epsn - 4 <= j < epsn, j >= 0),
           slot j % 4 holds j and original(j). A forall in R6's shape, with #[trigger] on the
           slot read (the term whose uses instantiate the forall; see ANNOTATION_EFFECTS). R5 R6
      Checkpoints (measured with the solution's new, handle and milestones; try each on a copy
      with tools/check-file <copy>). A "not all errors may have been reported" note beside
      these is harmless.
      With the stub's true: "postcondition not satisfied" on `final(self).cache.len() == 4`,
        and "precondition not satisfied" on the apply_op call and on the cache read.
      Without a's length bound: "possible arithmetic underflow/overflow" on
        `self.epsn = self.epsn + 1`.
      Without a's targets, or without mem's length: "precondition not satisfied" on the
        apply_op call (its `target(op) < old(mem).len()`).
      Without the cache's length: "precondition not satisfied" on cache.set and on the cache
        read, and "postcondition not satisfied" on `final(self).cache.len() == 4`.
      Without c: "postcondition not satisfied" on `final(self).wf()` and on the exec_all
        ensures.
      Without d: "postcondition not satisfied" on `r is Some ==> r->0 == original(…)`.
    */
// BEGIN SPEC
    spec fn wf(self) -> bool
// END SPEC
    {
        &&& self.ops@.len() <= u64::MAX
        &&& forall|j: int| 0 <= j < self.ops@.len() ==> target(#[trigger] self.ops@[j]) < self.mem0@.len()
        &&& self.mem.len() == self.mem0@.len()
        &&& self.mem@ == exec_all(self.mem0@, self.ops@.take(self.epsn as int))
        &&& self.cache.len() == 4
        // WHY: j >= 0: at the start fewer than 4 requests have run, and a negative j has no slot.
        &&& forall|j: int| self.epsn - 4 <= j < self.epsn && 0 <= j ==>
                #[trigger] self.cache@[j % 4] == (j as u64, original(self.mem0@, self.ops@, j))
    }

    /* SKELETON · new
      1. One struct literal: epsn 0, cache four placeholder pairs (vec![x; 4] is a Vec of 4
         copies of x), and the ghost fields from the arguments (Ghost(mem@) is fine after mem
         has moved into the struct: ghost code reads the parameter's value). Nothing to prove: at epsn == 0 the run of no
         requests is mem0 by unfolding exec_all once, and the ring's window is empty.
      Checkpoints. On the untouched stub (wf still true): "postcondition not satisfied" on
      `r.mem0@ == mem@` and on `r.cache.len() == 4`. With your wf and the stub's body:
      "postcondition not satisfied" on `r.wf()` and on `r.mem0@ == mem@`.
    */
// BEGIN SPEC
    fn new(mem: Vec<u64>, Ghost(ops): Ghost<Seq<AtomicOp>>) -> (r: Resp)
        requires
            ops.len() <= u64::MAX,
            forall|j: int| 0 <= j < ops.len() ==> target(#[trigger] ops[j]) < mem.len(),
        ensures
            r.wf(),
            r.epsn == 0,
            r.mem@ == mem@,
            r.ops@ == ops,
            r.mem0@ == mem@,
            r.cache.len() == 4,
// END SPEC
    {
        Resp { mem, epsn: 0, cache: vec![(0, 0); 4], ops: Ghost(ops), mem0: Ghost(mem@) }
    }

    /* SKELETON · handle
      1. psn == epsn, a new request. Call the milestone lemma_exec_all_step on (mem0, ops, psn):
         the run of the first psn + 1 requests is apply of request psn to the run of the
         first psn (R4). Run op on mem with the milestone apply_op, which returns the original
         word. Save (psn, word) in slot psn % 4 (R3; the slot it overwrites belongs to
         psn - 4, which leaves the window, R5). Then epsn + 1, which a's length bound keeps
         from overflowing, and return Some(word).                                     R4 R3 R5
      2. A duplicate inside the window: test psn < epsn first, then epsn - psn <= 4 (R8).
         Return the saved word, the second half of slot psn % 4 (R7). Leave mem and epsn
         alone (the ensures fix only those two; the cache is yours, through wf).          R8 R7
      3. Anything else: None, and leave mem and epsn alone.                                   R7
      Milestones (below the impl). apply_op: match the request (R1), read the old word BEFORE
      the write (R3), FETCH_ADD writes old.wrapping_add(addend) (R2), CMP_SWAP writes only on a
      match, then return the old word. lemma_exec_all_step: one =~= (R4).
      Checkpoints (try each on a copy with tools/check-file <copy>). A "not all errors may
      have been reported" note beside these is harmless.
      Without the lemma_exec_all_step call: "postcondition not satisfied" on
        `final(self).wf()` and on the exec_all ensures.
      `self.epsn - psn <= 4 && psn < self.epsn`, or `psn < self.epsn && psn + 4 >= self.epsn`,
        as the window test: "possible arithmetic underflow/overflow".
      Running a duplicate again through apply_op: "postcondition not satisfied" on
        `final(self).wf()` and on `r is Some ==> r->0 == original(…)`.
      Answering a duplicate from mem (the word's current value) instead of the slot:
        "postcondition not satisfied" on `r is Some ==> r->0 == original(…)`.
      In apply_op, `v + addend` instead of wrapping_add: "possible arithmetic
        underflow/overflow"; reading the word after the write: "postcondition not satisfied"
        on `v == old(mem)@[target(op)]`.
      In lemma_exec_all_step, without the =~=: "postcondition not satisfied" on its ensures.
    */
// BEGIN SPEC
    fn handle(&mut self, psn: u64, op: AtomicOp) -> (r: Option<u64>)
        requires
            old(self).wf(),
            psn < old(self).ops@.len(),
            op == old(self).ops@[psn as int],
        ensures
            final(self).wf(),
            final(self).ops@ == old(self).ops@,
            final(self).mem0@ == old(self).mem0@,
            final(self).cache.len() == 4,
            r is Some <==> old(self).epsn - 4 <= psn <= old(self).epsn,
            r is Some ==> r->0 == original(old(self).mem0@, old(self).ops@, psn as int),
            final(self).epsn == if psn == old(self).epsn { old(self).epsn + 1 } else { old(self).epsn as int },
            final(self).mem@ == exec_all(final(self).mem0@, final(self).ops@.take(final(self).epsn as int)),
            psn != old(self).epsn ==> final(self).mem@ == old(self).mem@,
// END SPEC
    {
        if psn == self.epsn {
            // WHY: the step lemma speaks only of ghost values, so it may come before the write.
            proof { lemma_exec_all_step(self.mem0@, self.ops@, psn as int); }
            let v = apply_op(&mut self.mem, op);
            self.cache.set((psn % 4) as usize, (psn, v));
            self.epsn = self.epsn + 1;
            Some(v)
        } else if psn < self.epsn && self.epsn - psn <= 4 {
            // WHY: the slot, not mem: mem's word may have changed since request psn ran.
            Some(self.cache[(psn % 4) as usize].1)
        } else {
            None
        }
    }
}

// MILESTONE (optional: change or delete)
// Run one request on the memory and return the word it found (R1, R2, R3).
fn apply_op(mem: &mut Vec<u64>, op: AtomicOp) -> (v: u64)
    requires
        target(op) < old(mem).len(),
    ensures
        final(mem)@ == apply(old(mem)@, op),
        v == old(mem)@[target(op)],
{
    match op {
        AtomicOp::FetchAdd { idx, addend } => {
            let v = mem[idx as usize];
            mem.set(idx as usize, v.wrapping_add(addend));
            v
        },
        AtomicOp::CmpSwap { idx, compare, swap } => {
            let v = mem[idx as usize];
            if v == compare {
                mem.set(idx as usize, swap);
            }
            v
        },
    }
}

// MILESTONE (optional: change or delete)
// One more request in the prefix is one more apply (R4).
proof fn lemma_exec_all_step(m0: Seq<u64>, ops: Seq<AtomicOp>, j: int)
    requires
        0 <= j < ops.len(),
    ensures
        exec_all(m0, ops.take(j + 1)) == apply(exec_all(m0, ops.take(j)), ops[j]),
{
    assert(ops.take(j + 1).drop_last() =~= ops.take(j));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start with the milestones: apply_op is R1 + R2 + R3 on one word, lemma_exec_all_step is R4.
    Then wf: list what handle needs to know when it starts (R6), including what new's requires
    said about the ghost stream. handle is then W1 with a third case, the new request.
H2. wf: the stream's length bound and targets, mem as long as mem0, mem@ the run of the first
    epsn requests, 4 cache slots, and the ring: for every j among the last 4 PSNs that have run,
    slot j % 4 holds (j, original(j)) (R5, R6). handle's new request: the lemma, apply_op, save
    the pair, epsn + 1. A duplicate: psn < epsn && epsn - psn <= 4 (R8), answer from the slot.
H3. wf's ring conjunct:
      forall|j: int| self.epsn - 4 <= j < self.epsn && 0 <= j ==>
          #[trigger] self.cache@[j % 4] == (j as u64, original(self.mem0@, self.ops@, j))
    the new request:
      proof { lemma_exec_all_step(self.mem0@, self.ops@, psn as int); }
      let v = apply_op(&mut self.mem, op);
      self.cache.set((psn % 4) as usize, (psn, v));
*/
