# Verus 18 · RDMA and interconnects

Catalog section for `verus/medium|hard/18_rdma_and_interconnects/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E132, E133, E134, M217. The learner solved M217 on verifier run 3 of 7, where runs 1-2 were tooling failures, in about 10-15 min. This does **not** count as a hint-free solve, because the first `cat` of problem.rs showed it the HINTS block, H3 included. It tested 3 checkpoints on scratch copies and all 3 matched.)

- **Model shape so far:** each pilot problem is one exec step or one proof fn: a responder check, a PSN lemma, a credit method. There is no state machine, channel, crash or leakage model yet. The GOAL opens with a `Model:` line: "InfiniBand Architecture Vol 1, RC transport only; this problem is …". E134 wrote "Named subset:" instead. Use `Model:` from now on.
- **Frozen names. Repeat them verbatim in later problems:**
  - `struct Mr { base: u64, len: u64, rkey: u32, remote_write: bool }` and `enum Status { Ok, RemoteAccessError }`. Results are specified as `st is Ok <==> (…)`, which needs no derive.
  - Region containment is written over int as `mr.base <= addr && addr + n <= mr.base + mr.len`. The function requires `mr.base + mr.len <= mem.len()`, and memory is `mem: &mut Vec<u8>`.
  - `spec fn psn_add(p: int, k: int) -> int { (p + k) % 0x100_0000 }`. Its hardware form is `add(p, k) & 0xFF_FFFF` on `u32`.
  - `struct Credits { avail: u32 }` with `fn try_consume(&mut self) -> (ok: bool)`, specified by `ok == (old(self).avail > 0)`. Use `==` rather than `==>`, so "never send" fails.
  - M218 extends `Mr` with the R_Key decode and does not rename it. M219 extends `Credits`, and M224 and H121 call `psn_add`.
- **State machines (not piloted yet, so use the H108 shape):**
  - Types: `pub struct <X>State`, `pub enum Step` whose parameters carry the nondeterminism.
  - Spec fns: `init(st)`, one spec fn per action `(st, st2, …)`, `next_step(st, st2, step)`, `safety(st)`, `inv(st)`. Never `state_machine!`.
  - Mediums freeze `inv`, or the struct well-formedness. Hards leave `inv` as `true // TODO`, with the three obligations as milestones.
  - The channel is a FIFO `Seq` that may drop a packet at any position, with no duplication and no reordering. Retransmission is the only source of duplicates. Every other deviation goes in the GOAL and the spec.
  - Every truncated counter has a ghost `nat` mirror plus a frozen window bound. There is no crash model and no leakage model.
- **Layout:**
  - Header: `// ID | Title | time | constructs`, where time is the catalog's Time column.
  - Then GOAL, the standard GUIDE block, `use vstd::prelude::*;` and any explicit lemma `use` lines, all outside `verus!`.
  - Structs get their own `// BEGIN SPEC … // END SPEC`. For a method, `/* SKELETON · <fn>` goes inside the `impl`, directly above the fn's BEGIN SPEC (E134).
  - HINTS H1-H3 come after `} // verus!`, and H3 is near-code.
  - Stubs: `false // TODO`, `Status::RemoteAccessError // TODO`, or `{}` for a proof fn. Solutions have one `// WHY:` per subtle line.
  - Paths: easy problems go in `verus/easy/E13x_slug/`, the rest in `verus/medium|hard/18_rdma_and_interconnects/<ID>_slug/`. The ANNOTATION_EFFECTS link is `../../` from easy folders and `../../../` from medium folders.
- **Cheatsheet:**
  - Order: Assumed / Seen before / New here, then a **The model.** paragraph that spells out every IB term at first use (MR, R_Key, NAK, PSN, WQE, RC). Then How to read, Reading the verifier output, one Part per fn, Traps, `## Cheatsheet`.
  - Cite IBA rules by number, as in C9-88: zero-length WRITEs are excluded via `requires payload.len() > 0`.
- **SKELETON:**
  - Numbered steps, each ending in right-aligned entry tags.
  - Then `Checkpoints.` in the forms `Without step k: "<msg>" on <code>` and `<wrong form>: …`.
  - Strings measured so far: "possible arithmetic underflow/overflow", "precondition not satisfied", "postcondition not satisfied", "assertion failed", "no method named `spec_bitand` found for struct `vstd::prelude::int`".
  - **Quote every frame invariant's exact index form.** For an offset copy: `0 <= k < a || a + i <= k < mem.len()` (the loop index is an offset from `a`). For a raw index (W1): `0 <= k < lo || i <= k < v.len()`. The M217 learner asked for this.
  - If a checkpoint also prints "recommendation not met" or "not all errors may have been reported", say that these notes are harmless.
- **Calibration:**
  - M217's SKELETON spells out the check order, the cast and all four invariants, and its R1/R6/R7/W1 rows add up to the solution.
  - Later mediums should leave at least one invariant or one bounds formula for the learner to derive.
  - Learner runs must cut the HINTS block out of problem.rs without displaying it (no `cat`).
- **Guide placeholders.** Never use the exercise's nouns: MR, region, key, rkey, PSN, packet, QP, WQE, CQ, credit, ACK, NIC, payload, status. Used so far:
  - E132: buffer-pool page runs, `first`/`count`/`e`/`p: u32`.
  - E133: 12-bit sequence numbers in `u16` registers, `x y a b`.
  - E134: parking `struct Lot { free, size }`.
  - M217: `enum Verdict { Accept, Reject }`, `cap off k: u64`, table slots with ticket `tag`/`want`, and a byte fill `[lo, hi)` with `b`.
  - Pick new non-network objects, and name them in "Part W: … objects that are not the exercise's (…)".
- **Measured facts. Cite these, don't re-probe:**
  - Exec `addr + n` overflows. Use `addr < base || n > len || addr - base > len - n`, or `x <= e && k <= e - x`. Each test is checked knowing the ones on its left.
  - `x as usize` from a `u64` is exact only once `x < v.len()` is known. The checker builds a library crate, so `usize` may have 32 bits, and a `usize` overflow prints two ✘ lines.
  - A loop over a `&mut Vec` forgets its length and the requires. Restate both: `v.len() == old(v).len()` and `a + payload.len() <= mem.len()`.
  - An `ensures` equation built from `subrange`, `+` and `Seq::new` closes entry by entry from the pointwise invariants, with no `=~=` step.
  - `by (bit_vector)` sees only its own `requires`. Write the bit fact about `add(p, k)`, not about the int `p + k`. The single line `assert((add(p,k) & 0xFF_FFFF) as int == psn_add(..)) by (bit_vector)` also passes.
  - In a spec `if`, the `else` branch needs `as int` when the `then` branch is a subtraction. A bare `self.f` in an ensures is rejected: write `old(self).f` or `final(self).f`.
  - For `bool` results specified with `<==>` or `==`, the ✔/✘ tree marks are unreliable. Name the counterexample input instead.
  - Single exits of the form `false`/`true` pass `ok == P` without help. Only the underflow needs the early return.


**Scope:** Verus 18 teaches how to verify RDMA and interconnect mechanisms on models. It covers memory-region and R_Key checks, MTT address translation, RC transport sequencing (24-bit PSNs, Go-Back-N, duplicate atomics), QP, send-queue and completion-queue rings, end-to-end and link-level credits, ordering of one-sided operations (write-then-flag, torn READs, FaRM per-line versions), KV-cache offload over RDMA and deadlock-free routing. It stays out of these neighbouring topics: generic packet parsing and sliding windows (Verus 14), the on-GPU paged KV block table (Verus 16), real-thread atomics and locks (Verus 08), the cache/DRAM hierarchy (Verus 17), the trading seqlock (Verus 20), and collectives such as ring all-reduce and 1F1B (Dafny 18 / Lean 22).

**Libraries and features:** vstd::prelude: Seq, Set, Map, Vec views, Ghost<T>, Seq::map_values with struct-building closures, Seq::new, drop_first, remove, update, take, subrange, and spec `add` (wrapping). vstd::arithmetic::div_mod: lemma_mod_multiples_vanish, lemma_fundamental_div_mod, lemma_mod_bound, lemma_small_mod. Proof modes: `by (bit_vector)` with `requires`, `by (compute)`, reveal_with_fuel. Struct invariants: #[verifier::type_invariant] with use_type_invariant. Machine arithmetic: u8/u32/u64 wrapping_add and wrapping_sub specs. Data: #[derive(Clone, Copy)] enums and structs in Vec, and match on enum pairs. Not used: verus_state_machines_macros (state_machine!, tokenized_state_machine!), which --no-cheating rejects. vstd::atomic_ghost and vstd::thread are available but deliberately not used, because the remote NIC is not a Rust thread.

**Modeling rules** (every problem in this topic states these):

- Named subset, stated in every GOAL: InfiniBand Architecture Vol 1, RC transport only. Verbs: RDMA WRITE, RDMA READ, SEND, and 8-byte ATOMIC FETCH_ADD/CMP_SWAP. The PSN is 24 bits. QP states are RESET/INIT/RTR/RTS/ERR only. Link-level flow control is reduced to FCTBS/FCCL (12-bit), one VL and 64-byte blocks. Access flags use the ibverbs values LOCAL_WRITE=1, REMOTE_WRITE=2, REMOTE_READ=4, REMOTE_ATOMIC=8. R_Key = (24-bit MR index << 8) | 8-bit key (mlx5-style mkey). Extended atomics use only the mlx5 masked fetch-add with 16-bit fields.
- Host memory is a Vec<u8>/Seq<u8> (byte addresses) or a Vec<u64>/Seq<u64> (word addresses) indexed from 0. Addresses are u64. The page size is fixed at 4096. Cache lines are the atomic units of the model. Sizes are fixed in the spec before any general version.
- NICs, fabric and the remote host are spec-level state machines: a frozen state struct plus `spec fn init`, `spec fn next` (an enum of actions, with nondeterminism as action parameters) and the safety property, proved via Init => Inv, Inv && Next => Inv', Inv => Safety. Alternatively they are exec structs with Ghost fields whose requires clauses model the environment. state_machine! and tokenized_state_machine! are NOT available under --no-cheating.
- The channel model is frozen per problem. The default is a FIFO Seq that may drop a packet at any position, with no network duplication (duplicates arise only from retransmission) and no reordering. This models one RC path, which IB delivers in order, and deliberately departs from the BUILD_SPEC protocol default (a multiset that can lose, duplicate and reorder). Any other deviation (ACKs reordered or duplicated, completions in any order across QPs) is stated in the GOAL and encoded in the spec.
- One RDMA READ reads its cache lines in an unspecified order, each line atomically. Separate READs/WRITEs on one RC QP are placed in post order. Nothing is ordered across QPs.
- Completions on one QP arrive in post order. Across QPs, or across different WR kinds where the GOAL says so, they arrive in any order.
- Every truncated hardware counter (24-bit PSN, 12-bit FCTBS/FCCL, 8-bit key or line version, 32-bit CQ index) is paired with an unbounded ghost nat mirror and a frozen window bound: < 2^23 outstanding PSNs, a credit interval of at most 2048 blocks, < 256 rebinds or versions during a read, at most N outstanding CQEs.
- Time, where needed, is an integer cycle or event counter. Safety only: invariants and 'never' properties, no liveness or eventual delivery. 'No stall' is phrased as a state invariant, for example 'a full send queue contains a signaled WQE'.
- No floats. Payloads are u8/u64 or ghost int tags. Numeric specs use int, with exec-to-int bridges by (bit_vector).
- Concurrency is an interleaving of modeled steps (writer, reader DMA, NIC), not vstd threads or atomics.
- Medium protocol problems give the inductive invariant (or the struct well-formedness) in the SKELETON or the frozen spec. Exception: sq_selective_signaling freezes only the public safety predicate, and its lesson is strengthening it. Hard problems make the learner write the invariant.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E132 | Access inside a memory region | easy | 1-3 min |  |
| E133 | PSN addition by masking | easy | 2-3 min |  |
| E134 | Spend a send credit | easy | 1-2 min |  |
| M217 | One-sided WRITE stays in its region | medium | 10-15 min |  |
| M218 | R_Key decode and stale-key rejection | medium | 15-20 min |  |
| M219 | End-to-end credits from lossy ACKs | medium | 10-15 min |  |
| M220 | QP states and flush on error | medium | 10-15 min |  |
| M221 | Selective signaling never stalls the send queue | medium | 10-15 min |  |
| M222 | Poll a CQ by its owner bit | medium | 15-20 min |  |
| M223 | Segment a WRITE into MTU packets | medium | 10-15 min |  |
| M224 | Cumulative ACK with 24-bit PSNs | medium | 15-20 min |  |
| M225 | Masked fetch-and-add on 16-bit fields | medium | 15-20 min |  |
| M226 | Data before flag on one RC queue pair | medium | 15-20 min |  |
| M227 | Header-only version check tears | medium | 10-15 min |  |
| M228 | XY routing on a 4x4 mesh | medium | 15-20 min |  |
| H120 | MTT translation: DMA touches only registered pages | hard | 1-1.5 h |  |
| H121 | Go-Back-N delivers each WRITE exactly once | hard | 1-1.5 h |  |
| H122 | Duplicate atomics answered from the responder cache | hard | 1-1.5 h |  |
| H123 | Link-level credits with 12-bit FCTBS/FCCL | hard | 1.5-2 h |  |
| H124 | KV-cache offload never reads a block in flight | hard | 1.5-2 h |  |
| H125 | FaRM per-line versions make one READ consistent | hard | 1-1.5 h |  |
| H126 | Dateline virtual channels break the ring cycle | hard | 1-1.5 h |  |
| H164 | Ring all-reduce for every n | hard | 1-2 h |  |

#### E132 · Access inside a memory region

`mr_bounds_check` · easy · 1-3 min

- **Spec:** `fn in_region(base: u64, len: u64, addr: u64, n: u64) -> (r: bool)` requires `base as int + len as int <= u64::MAX` and ensures `r <==> (base <= addr && addr as int + n as int <= base as int + len as int)`. This is the responder's R_Key bounds check for one MR (IB RC, bounds only).
- **Constructs:** overflow-safe comparison in u64, `as int` in ensures
- **Notes:** The trap: the naive `addr + n <= base + len` gives 'possible arithmetic underflow/overflow' (re-probed). `n <= len && addr - base <= len - n` passes. The spec as written allows zero-length accesses at any addr in [base, base+len].

#### E133 · PSN addition by masking

`psn_add_mask` · easy · 2-3 min

- **Spec:** `proof fn lemma_psn_add_hw(p: u32, k: u32)` requires `p < 0x100_0000 && k < 0x100_0000` and ensures `(add(p, k) & 0xFF_FFFF) as int == (p as int + k as int) % 0x100_0000`. In words, the NIC's 32-bit add-then-mask computes 24-bit PSN arithmetic.
- **Constructs:** by (bit_vector) with requires, spec wrapping `add`
- **Notes:** Stated as a proof fn on purpose: an if/else body passes an exec `psn_next` automatically, so the mask lesson would be lost. The empty body fails (re-probed). Do not bind int expressions inside the bit_vector assert.

#### E134 · Spend a send credit

`spend_a_credit` · easy · 1-2 min

- **Spec:** `struct Credits { avail: u32 }` has `fn try_consume(&mut self) -> (ok: bool)`, which ensures `ok == (old(self).avail > 0)` and `final(self).avail == if ok { old(self).avail - 1 } else { old(self).avail }`. The sender may transmit only while it holds a credit.
- **Constructs:** &mut self, old/final on struct fields
- **Notes:** Warm-up for the credit problems. The `==` on ok rules out 'never send'.

#### M217 · One-sided WRITE stays in its region

`rdma_write_region` · medium · 10-15 min

- **Spec:** Types: `Mr { base: u64, len: u64, rkey: u32, remote_write: bool }` and `enum Status { Ok, RemoteAccessError }`. `fn rdma_write(mem: &mut Vec<u8>, mr: &Mr, rkey: u32, addr: u64, payload: &Vec<u8>) -> (st: Status)` requires `mr.base + mr.len <= old(mem).len()` (as int) and ensures `st is Ok <==> (rkey == mr.rkey && mr.remote_write && mr.base <= addr && addr + payload.len() <= mr.base + mr.len)` (as int). If st is Ok, `final(mem)@ == old(mem)@.subrange(0, addr) + payload@ + old(mem)@.subrange(addr + payload.len(), old(mem).len())`. If st is RemoteAccessError, `final(mem)@ == old(mem)@`.
- **Constructs:** Vec::set copy loop, frame invariants (bytes before/after unchanged), =~= on subrange concatenation, overflow-safe bounds, enum status
- **Notes:** The `<==>` rules out 'always error'. The concatenation equation implies that no byte outside [addr, addr+n) changes. The IB behaviour it models: an R_Key, bounds or permission violation NAKs with Remote Access Error and places no data. The copy loop was re-probed (p09).

#### M218 · R_Key decode and stale-key rejection

`rkey_decode_and_rebind` · medium · 15-20 min

- **Spec:** An R_Key is (index << 8) | key: a 24-bit MR index and an 8-bit key. Types: `MrTable { entries: Vec<MrEntry>, gens: Ghost<Seq<nat>> }` and `MrEntry { valid: bool, key: u8, base: u64, len: u64, flags: u8 }`. The frozen wf is: gens.len() == entries.len(), every `entries[i].key == gens[i] % 256`, and base + len <= u64::MAX. (1) `fn check(&self, rkey: u32, addr: u64, n: u64, op: Op) -> (ok: bool)` ensures ok <==> entry rkey/256 exists, is valid, has key == rkey % 256, covers [addr, addr+n), and has the op's flag bit, where flag bit b means `(flags / 2^b) % 2 == 1` (REMOTE_WRITE=2, REMOTE_READ=4, REMOTE_ATOMIC=8). Atomics also need addr % 8 == 0 && n == 8. (2) `fn rebind(&mut self, idx: usize, base: u64, len: u64, flags: u8)` keeps wf, sets the entry, bumps the key with u8 wrapping_add and sets gens[idx] + 1, leaving the other entries unchanged. (3) `proof fn lemma_stale(t: MrTable, idx, g: nat, rkey, ...)`: an rkey whose key is g % 256, issued at generation g with gens[idx] - 256 < g < gens[idx], makes check return false.
- **Constructs:** by (bit_vector) for >>/& vs / and %, u8 wrapping_add paired with a ghost nat generation, flag bits (ibverbs values), struct wf maintained by &mut self
- **Notes:** Re-probed: the decode `(rkey >> 8, rkey & 0xFF)` and the flag test `flags & 2 != 0` FAIL without bit_vector asserts and pass with them. `k.wrapping_add(1) == (k+1) % 256` and the stale-key modular fact are automatic, so the work is the bridges plus keeping wf through rebind (Vec::set on a struct plus a ghost Seq update). Trap: `addr + n` overflow in the cover test (reuse the mr_bounds_check form). If the pilot measures more than 20 min, move lemma_stale into a fourth easy warm-up.

#### M219 · End-to-end credits from lossy ACKs

`e2e_credits_type_invariant` · medium · 10-15 min

- **Spec:** `Sender { sent: u64, limit: u64, posted: Ghost<nat> }` has the `#[verifier::type_invariant]` sent <= limit <= posted@. Here posted is the receiver's total posted receives. ACKs advertise an absolute limit and may be lost, duplicated or reordered. The public view uses closed spec accessors sent_spec, limit_spec and posted_spec. `fn on_ack(&mut self, adv: u64, Ghost(now): Ghost<nat>)` requires adv <= now and old posted <= now. It ensures posted == now, limit == max(old limit, adv) and sent unchanged. `fn try_send(&mut self) -> (ok: bool)` ensures `ok <==> old sent < old limit`, sent' == sent + (ok ? 1 : 0), posted unchanged. A spec-level `proof fn lemma_no_rnr(s: &Sender)` ensures sent_spec <= posted_spec, so no SEND ever finds an empty receive queue (no RNR NAK).
- **Constructs:** #[verifier::type_invariant], use_type_invariant, Ghost fields and Ghost params, closed spec accessors, max over stale messages
- **Notes:** Re-probed trap: the type invariant is checked after each field assignment, so assigning `limit` before `posted` fails with 'value may fail to meet its declared type invariant after assignment'. lemma_no_rnr needs use_type_invariant in a proof fn. Subset: the AETH credit count is reduced to an absolute message limit. The iff on ok rules out 'never send' and the max rules out 'trust the latest ACK' (a reordered stale ACK would shrink the limit, which is harmless here but specified away).

#### M220 · QP states and flush on error

`qp_state_flush` · medium · 10-15 min

- **Spec:** Types: `enum QpState { Reset, Init, Rtr, Rts, Err }` and `Qp { state: QpState, outstanding: Vec<u64> /* wr_ids */ }`, with the frozen spec fn `allowed(from, to)` = {Reset->Init, Init->Rtr, Rtr->Rts, any->Err, any->Reset}. `fn modify(&mut self, to: QpState) -> (ok: bool)` ensures ok == allowed(old state, to). On success the state is `to`; ->Reset discards outstanding and ->Err is only via to_error. On failure nothing changes (`*final(self) == *old(self)`). `fn post_send(&mut self, wr_id: u64) -> (ok: bool)` ensures ok == (state is Rts) and appends iff ok. `fn to_error(&mut self) -> (cqes: Vec<Cqe>)` sets Err and ensures `cqes@ == old(self).outstanding@.map_values(|id: u64| Cqe { wr_id: id, status: FlushErr })` (post order), leaving outstanding empty. wf: outstanding nonempty ==> state is Rts or Err-pending is impossible, i.e. outstanding nonempty ==> state is Rts.
- **Constructs:** enum state machine with match on enum pairs, iff-specified transitions, Seq::map_values with a struct closure, building a Vec in a loop to an exact Seq equality, struct wf
- **Notes:** The IB QP state subset leaves out SQD/SQE. The iff specs rule out 'reject everything'. It teaches flush semantics (completions in post order with WR_FLUSH_ERR), which no other entry covers. Re-probed: map_values with a struct closure and the subrange loop invariant `r@ == flushed(ids@.subrange(0, i))` verify. Card NOTE: the whole-struct equality is written `*final(self) == *old(self)`, and the loop trigger is `(#[trigger] r@[k]).wr_id`. If modify Rts->Init must be rejected, the table above already does so.

#### M221 · Selective signaling never stalls the send queue

`sq_selective_signaling` · medium · 10-15 min

- **Spec:** Send queue depth D = 8. `Sq { pi: u64, ci: u64, run: u64, sig: Ghost<Set<nat>>, done: Ghost<nat> }`: pi/ci are the producer/consumer counters, run is the number of unsignaled WQEs posted since the last signaled one, sig is the set of signaled indices, and done is how many WQEs the NIC has executed. Frozen public `safe()`: `ci <= done <= pi <= ci + 8 && (pi == ci + 8 ==> exists j: sig.contains(j) && ci <= j < pi)` (a full queue always holds a signaled WQE whose CQE will free it). `fn post(&mut self, want: bool) -> (r: Option<bool>)` returns None iff pi == ci + 8, with the state unchanged. Otherwise it returns Some(s) with `s == (want || old run == 7)` (forced signaling) and pi + 1, and it ensures that the slot it overwrites was executed (`old pi >= 8 ==> old pi - 8 < done`). `fn nic_exec(&mut self)` advances done (requires done < pi). `fn on_cqe(&mut self, j: u64)` requires sig.contains(j) and ci <= j < done, and sets ci = j + 1. Every op requires and ensures the learner's `wf()`, which must imply safe().
- **Constructs:** ghost Set of signaled indices, learner-strengthened invariant (safe() alone is not inductive), exists witness in a struct invariant, iff-specified forced signaling
- **Notes:** Reshaped from the draft, whose guarantee was vague. Probed (q3): the inductive strengthening is `run <= 7 && (pi > run ==> sig.contains(pi - run - 1))`, and post verifies with one witness assert. Without the witness: 'postcondition not satisfied'. With safe() as the only invariant: 'assertion failed'. The lesson is that unsignaled WQEs are reclaimed only through a later signaled CQE, so the host must signal at least once per D posts. Give the strengthening's shape in HINTS H3, not in the spec. Add an overflow precondition `pi < 2^63`.

#### M222 · Poll a CQ by its owner bit

`cq_owner_bit_ring` · medium · 15-20 min

- **Spec:** A CQ has N = 8 slots. Types: `Cqe { wr_id: u64, owner: u8 }` and `Cq { slots: Vec<Cqe>, ci: u32, ci_g: Ghost<nat>, hist: Ghost<Seq<u64>> }`. The frozen wf is: slots.len() == 8, ci == ci_g % 2^32, and ci_g <= L <= ci_g + 8 where L = hist.len() (no overrun). Every slot i < 8 holds `(hist[l], (l/8) % 2)` with l = i + 8*((L-1-i)/8) if i < L, else owner == 1. `fn nic_write(&mut self, wr_id: u64)` requires L - ci_g < 8, models the NIC's DMA of entry L into slot L % 8 with owner (L/8) % 2, pushes hist and keeps wf. `fn poll(&mut self) -> (r: Option<u64>)` returns Some(hist[ci_g]) and advances ci (wrapping) and ci_g iff ci_g < L. Otherwise it returns None with the state unchanged. The exec check must be `slots[ci & 7].owner == ((ci >> 3) & 1) as u8`.
- **Constructs:** bit_vector index split (ci & 7, (ci >> 3) & 1), wrapping u32 consumer index vs a ghost nat, quantified ring-content invariant, Seq push in a ghost history
- **Notes:** The owner-bit convention is frozen as above (mlx5-like; initial owner 1 = hardware-owned on the first pass). The mod-of-mod facts relating ci and ci_g are automatic, and the bit splits need bit_vector (both re-probed in p10). The work is the slot invariant under nic_write and the stale-entry case of poll (the slot holds entry L-8 with the opposite phase, or the initial owner 1). The Some/None iff rules out returning stale CQEs.

#### M223 · Segment a WRITE into MTU packets

`mtu_segmentation` · medium · 10-15 min

- **Spec:** `fn segment(len: u32, mtu: u32, start_psn: u32) -> (pkts: Vec<Pkt>)` builds `Pkt { op: Opc /* First | Middle | Last | Only */, psn: u32, off: u32, plen: u32 }`. It requires 1 <= len <= 2^31, mtu in {256, 512, 1024, 2048, 4096} and start_psn < 2^24. It ensures: pkts nonempty; pkts[0].off == 0; for each k + 1 < count, pkts[k+1].off == pkts[k].off + pkts[k].plen and pkts[k].plen == mtu; the last packet has 1 <= plen <= mtu and off + plen == len; psn_k == (start_psn + k) % 2^24; op is Only iff count == 1, else First at k = 0, Last at the end and Middle otherwise.
- **Constructs:** loop pushing Copy structs with a running offset, PSN increment by mask (bit_vector), shape invariants over Seq<Pkt> with exact opcode placement
- **Notes:** Reshaped from the draft. The draft's explicit `count == ceil(len/mtu)` is dropped: it is nonlinear in a variable mtu and is implied by the contiguity clauses, which determine the output uniquely. The reassembly lemma is also dropped (it restated contiguity), which keeps the entry in the medium band. The opcode subset is RDMA_WRITE_FIRST/MIDDLE/LAST/ONLY. Packets carry descriptors (off, plen), as the NIC gather engine does, not copied data. Trap: the opcode of packet k depends on whether it is the last one, so the loop decides 'last' from `remaining <= mtu` before pushing.

#### M224 · Cumulative ACK with 24-bit PSNs

`cumulative_ack_24bit` · medium · 15-20 min

- **Spec:** `Req { una: u32, nxt: u32, una_g: Ghost<nat>, nxt_g: Ghost<nat> }` has the frozen wf `una == una_g % 2^24 && nxt == nxt_g % 2^24 && una_g <= nxt_g < una_g + 2^23`. `fn on_ack(&mut self, a: u32) -> (retired: u32)` (a < 2^24) keeps wf and nxt_g. For every s with una_g <= s < nxt_g and s % 2^24 == a, the final una_g == s + 1 and retired == s + 1 - old una_g. If no such s exists (stale, duplicate or bogus ACK), the state is unchanged and retired == 0.
- **Constructs:** ghost unbounded mirror of a truncated counter, wrapping_sub + mask bridged by bit_vector, lemma_mod_multiples_vanish, assert forall for uniqueness in the window
- **Notes:** Re-probed solution (p12, 6 verified): hw_dist plus two empty-body helper lemmas (window distance, uniqueness) and about 40 lines. Monolithic attempts hit rlimit, so the SKELETON should suggest the helper lemmas. The spec quantifies over the unbounded s, so a learner cannot just restate the masked formula. The modular helper lemmas are automatic (q4); the lesson is the hardware-to-ghost bridge and the uniqueness quantifier.

#### M225 · Masked fetch-and-add on 16-bit fields

`masked_fetch_add` · medium · 15-20 min

- **Spec:** `spec fn lane(x: u64, k: u64) -> u64 { (x >> (16*k)) & 0xFFFF }`. `fn masked_fa(word: &mut u64, add_v: u64) -> (old_v: u64)` ensures `old_v == *old(word)` and `forall k < 4: lane(*final(word), k) == add(lane(old_v, k), lane(add_v, k)) & 0xFFFF`. This is the mlx5 masked atomic fetch-add with field boundaries at bits 15/31/47/63, so carries never cross fields. A proof fn adds field isolation between clients: if lane(add_v, j) == 0 then lane j is unchanged.
- **Constructs:** by (bit_vector) per lane with requires, spec wrapping add, assert forall over a finite lane index, &mut u64
- **Notes:** Re-probed: the SWAR formula `((a & !H).wrapping_add(b & !H)) ^ ((a ^ b) & H)`, H = 0x8000_8000_8000_8000, verifies (10 verified) with four per-lane bit_vector asserts. A wrong formula fails ('requires not satisfied'), and the bare body fails. A per-lane shift-and-mask loop is also a valid solution but needs a bit_vector invariant with a variable shift. The GOAL should give H's role (field top bits) as a hint, not the formula.

#### M226 · Data before flag on one RC queue pair

`write_then_flag` · medium · 15-20 min

- **Spec:** The requester's frozen program `prog(data: Seq<int>)` issues, for each message i, `Write(i, data[i])` (its own data slot i >= 0) and then `Write(F, i + 1)` with F = -1. The responder places a prefix of ops in post order (RC in-order placement, frozen). Memory is a Map<int, int> with init {F: 0}, and `apply(m, ops)` is a recursive spec over ops.drop_last(). Prove: for every k <= prog(data).len(), with m = apply(init, prog(data).take(k)), if m[F] == j + 1 then for all i <= j, m.dom().contains(i) && m[i] == data[i].
- **Constructs:** recursive spec over a Seq prefix, induction with a strengthened statement (k even/odd), Map::insert, =~= on take/drop_last
- **Notes:** FIXED. The draft used one data slot D and claimed m[F] == j+1 ==> m[D] == data[j]. That is false: after 2j+3 ops the next message's data has overwritten D while F still says j+1. Probe q2 proves the counterexample data = [5, 7], k = 3. With per-message slots, the empty body fails (q2), so the problem is not automatic. The learner strengthens to 'after 2i ops, F == i and slots < i hold data; after 2i+1 ops, also slot i holds data[i]'. It teaches why poll-on-flag relies on in-order placement within one QP and on the writer not reusing a buffer the flag still covers.

#### M227 · Header-only version check tears

`header_version_torn_read` · medium · 10-15 min

- **Spec:** The object has two cache lines: line 0 = (version, a) and line 1 = b. Version v commits (hist_a(v), hist_b(v)) (frozen spec fns with hist_b injective, e.g. hist_b(v) = v), and a writer step installs the next version in both lines. One RDMA READ reads each line exactly once in any order, each line atomically. The reader accepts once both lines are read and returns (version, a, b). Prove `exists|t: Seq<Ev>| well_formed(t) && accepted(run(t)) && !consistent(run(t))`, where consistent means (a, b) == (hist_a(v), hist_b(v)) for the observed v, and well_formed requires each ReadLine(i) exactly once.
- **Constructs:** exists by explicit witness trace, reveal_with_fuel or by (compute) on a concrete run, choose/case split to refute consistency
- **Notes:** Re-probed (p07): the witness is [ReadLine(1), Write, ReadLine(0)], with fuel 4 and a drop_last =~= chain, or by (compute). It shows that a version in one line cannot vouch for the other lines of the same READ, which motivates farm_line_versions. Freeze hist_a/hist_b so that the versions differ (otherwise 'inconsistent' is unsatisfiable).

#### M228 · XY routing on a 4x4 mesh

`xy_routing_mesh` · medium · 15-20 min

- **Spec:** On a 4x4 mesh, nodes are (x, y) with x, y < 4, and a channel is (from node, dir in {E, W, N, S}). `fn route(src, dst) -> (r: Vec<Chan>)` returns the dimension-order route. It ensures: every channel is a valid mesh link; the first leaves src, each starts where the previous ends, and the last ends at dst (empty iff src == dst); length == |dx| + |dy|; no X hop follows a Y hop; and the frozen `rank` (E at x -> x, W at x -> 3 - x, N at y -> 10 + y, S at y -> 13 - y) strictly increases along the route. This rank is the Dally-Seitz witness that the channel dependency graph of all XY routes is acyclic.
- **Constructs:** two loops pushing structs, path-shape invariants over Seq, monotone-rank invariant, signed/unsigned index care
- **Notes:** The rank is frozen at medium tier; discovering one is the hard dateline problem. The exact length, valid-link and endpoint clauses rule out trivial routes. Checked by hand: X ranks lie in 0..3 and Y ranks in 10..13, so they increase across the X-to-Y turn.

#### H120 · MTT translation: DMA touches only registered pages

`mtt_translation` · hard · 1-1.5 h

- **Spec:** The page size is 4096. MR = { va: u64 (page-aligned), len: u64, mtt: Vec<u64> }, where the mtt entries are page-aligned physical frames < 2^52 and mtt.len() == ceil(len/4096), with va + len <= u64::MAX. `spec fn pa_of(mr, a) = mtt[(a - va)/4096] + (a - va) % 4096`. `fn translate(mr, addr, n) -> Option<Vec<Seg>>` with `Seg { pa: u64, slen: u64 }` returns None iff n == 0 or [addr, addr+n) is not inside [va, va+len). On Some(segs): each slen > 0, each segment lies within one registered frame (exists k: mtt[k] <= pa && pa + slen <= mtt[k] + 4096), there are at most n/4096 + 2 segments, and the flattened address sequence of the segments equals `Seq::new(n, |i| pa_of(mr, addr + i))`.
- **Constructs:** page-boundary splitting loop, / and % by literal 4096, recursive spec flattening segments to addresses, push/concat lemma, overflow-safe bounds
- **Milestones:**
  1. lemma_pa_contiguous: if va <= a and (a + 1 - va) % 4096 != 0 then pa_of(mr, a + 1) == pa_of(mr, a) + 1
  2. lemma_addrs_push: addrs(segs.push(s)) =~= addrs(segs) + Seq::new(s.slen, |i| s.pa + i)
  3. loop invariant: addrs(segs@) == Seq::new(cur - addr, |i| pa_of(mr, addr + i)) and a bound on segs.len() in terms of pages crossed
  4. corollary lemma: every physical address touched lies in some mtt frame (isolation)
- **Notes:** Named subset: the mlx MPT/MTT translation with a single page size and a page-aligned base. Solution path (one line): loop with cur; seg len = min(remaining, 4096 - (cur - va) % 4096); push; prove the invariant with lemma_addrs_push and lemma_pa_contiguous by induction on slen. Literal div/mod is linear, so automation helps. The segment-count bound was restated from ceil(n/4096)+1 to n/4096 + 2 to avoid a ceil; tighten in the pilot if desired.

#### H121 · Go-Back-N delivers each WRITE exactly once

`gbn_exactly_once` · hard · 1-1.5 h

- **Spec:** A spec state machine for the IB RC subset: single-packet WRITE messages, cumulative ACK carrying the next expected PSN, timeout-only retransmission and unbounded nat PSNs. The state is posted: Seq<int>, nxt, una, fwd: Seq<(nat, int)>, back: Seq<nat>, epsn, delivered: Seq<int>. Actions: Post(v); Send (requires nxt < posted.len(), pushes (nxt, posted[nxt]) and does nxt+1); Timeout (nxt := una); DropFwd(i); DropBack(i); Recv (takes the head of fwd; if psn == epsn it delivers and does epsn+1; it always pushes an ACK of epsn); RecvAck (una := max(una, a)). Both channels are FIFO and lossy. Prove init ==> inv, inv && next ==> inv', and inv ==> delivered.len() <= posted.len() && delivered == posted.take(delivered.len()): in order, no duplicates, no gaps, no corruption.
- **Constructs:** plain spec-fn state machine (no state_machine! macro), learner-written inductive invariant, Seq quantifiers over channel contents, drop_first/remove/push lemmas, case split per action
- **Milestones:**
  1. inv (learner writes): delivered == posted.take(epsn), epsn <= posted.len(), nxt <= posted.len(), una <= epsn, every fwd packet (p, d) has p < posted.len() && d == posted[p], every ACK in back <= epsn
  2. lemma_recv_preserves: the Recv case, including the duplicate (p < epsn) and ahead (p > epsn) branches
  3. lemma_send_timeout_preserves: Send/Timeout/Drop cases
  4. lemma_safety: inv ==> delivered == posted.take(delivered.len())
- **Notes:** The channel model is frozen: FIFO, loss at any position, no network duplication or reordering; duplicates come only from Timeout. Solution path (one line): the invariant in milestone 1 plus one lemma per action; drop/remove need `assert forall` over the shifted indices. Must be a plain spec-fn machine, since state_machine! is rejected under --no-cheating (re-probed). Candidate for a shared [Rnn] with Dafny 18 'RC Go-Back-N'. 24-bit truncation is deliberately left to cumulative_ack_24bit.

#### H122 · Duplicate atomics answered from the responder cache

`atomic_replay_cache` · hard · 1-1.5 h

- **Spec:** An RC responder for 8-byte FETCH_ADD and CMP_SWAP. Ghost state: ops: Seq<AtomicOp> (the requester's stream by PSN, each with a word index < mem.len()) and mem0 (the initial memory). K = 4 outstanding atomics (max_dest_rd_atomic). The struct is `Resp { mem: Vec<u64>, epsn: u64, cache: Vec<(u64, u64)> /* len 4 */ }`. `fn handle(&mut self, psn: u64, op: AtomicOp) -> (r: Option<u64>)` requires op == ops[psn] and psn < ops.len(). If psn == epsn it executes, returns Some(result(psn)) and does epsn + 1. If epsn - 4 <= psn < epsn (as int), it returns Some(result(psn)) with mem and epsn unchanged (no re-execution). Otherwise it returns None and changes nothing. Always mem@ == exec_all(mem0, ops.take(epsn)). result(j) is the target word's value before op j in the sequential execution; FA uses wrapping add, and CAS writes only on a match.
- **Constructs:** exec struct with ghost history, recursive spec exec_all over a prefix, ring cache indexed by psn % 4, FA via wrapping add, CAS compare, Vec::set
- **Milestones:**
  1. lemma_exec_all_step: exec_all(mem0, ops.take(j + 1)) == apply(exec_all(mem0, ops.take(j)), ops[j])
  2. wf (learner writes): mem@ == exec_all(mem0, ops.take(epsn)) and, for all j in [epsn - 4, epsn) with j >= 0, cache[j % 4] == (j, result(j))
  3. execute path preserves wf (cache slot epsn % 4 is the one evicted)
  4. duplicate path returns cache[psn % 4].1 == result(psn)
- **Notes:** IB fact: a duplicate atomic must not be re-executed, since it is not idempotent; the responder replays the saved original value. Solution path (one line): with the wf from milestone 2, the execute case does mem.set and cache.set at epsn % 4 and uses lemma_exec_all_step, and the duplicate case reads the cache. % 4 is linear. Distinct from gbn_exactly_once: it is about non-idempotent operations and an exec replay cache, not a channel invariant.

#### H123 · Link-level credits with 12-bit FCTBS/FCCL

`link_credits_12bit` · hard · 1.5-2 h

- **Spec:** IB link-level flow control, reduced to one VL, 64-byte blocks, a receive buffer of C = 1024 blocks and data packets of 1..=64 blocks. The sender keeps FCTBS = blocks sent mod 4096 and the last FCCL received. It may send b blocks iff `(fccl - (fctbs + b)) % 4096 <= 2048`. The receiver keeps ABR mod 4096 and buf, and advertises FCCL = (ABR + C - buf) % 4096; a Drain action frees buffer blocks. The forward FIFO carries Data(b) and Fc(fctbs) packets, and an Fc resyncs ABR := fctbs. The back FIFO carries FCCL. Both FIFOs are lossy, and every truncated counter has a frozen unbounded ghost mirror (T, abr_g, Lg). Prove buf <= C in every reachable state.
- **Constructs:** spec state machine with ghost unbounded mirrors, positional FIFO invariant (suffix sums behind each Fc packet), recursive Seq sum + push/drop/remove lemmas, 12-bit modular window lemma
- **Milestones:**
  1. lemma_sum_data: sum of Data blocks under push, drop_first and remove(i)
  2. FIFO resync invariant: for each Fc(t) at position p in fwd, t <= T and the data blocks after p sum to <= T - t; plus sum(fwd data) <= T - abr_g
  3. limit monotonicity: Lg and every FCCL mirror in back are <= abr_g + C - buf, and T <= Lg
  4. lemma_window12: 0 <= Lg - T <= 2048 && 1 <= b <= 64 ==> ((Lg - (T + b)) % 4096 <= 2048 <==> T + b <= Lg)
  5. safety: buf + sum(fwd data) <= C
- **Notes:** Solution path (one line): the invariants in milestones 2-3 give buf + inflight <= buf + T - abr_g <= C. Resync is safe because the FIFO puts every earlier data packet ahead of the Fc. lemma_window12 verifies with an EMPTY body (re-probed q4), so it is a free milestone. The FIFO and ghost-mirror invariants are the work. Feasibility caveat: this is the longest entry. Fallback: make data packets lossless (drop the resync action) or fix C = 256, and keep the FIFO lemma as a milestone.

#### H124 · KV-cache offload never reads a block in flight

`kv_offload_rdma` · hard · 1.5-2 h

- **Spec:** `enum Blk { Gpu(u32), Evicting(u32, u32), Remote(u32), Fetching(u32, u32) }` (gpu slot, remote slot). `Offload { st: Vec<Blk>, gpu_used: Vec<bool>, rem_used: Vec<bool> }` has ghost content tags `content: Seq<int>` (per logical block), `gpu_mem` and `rem_mem: Seq<int>` (per slot). Frozen DMA model: an RDMA WRITE (evict) copies gpu_mem[g] to rem_mem[r] at its completion; an RDMA READ (fetch) copies rem_mem[r] to gpu_mem[g] at its completion; completions arrive in any order (several QPs), so `complete(b)` may be called on any in-flight block. Ops: `read_block(b) -> Option<u32>` returns Some(g) iff st[b] is Gpu(g), and then gpu_mem[g] == content[b]; `append(b, v)` succeeds iff st[b] is Gpu and updates content[b] and gpu_mem[g]; `evict(b)` and `fetch(b)` allocate a free destination slot (None iff none is free or b is in the wrong state); `complete(b)` performs the copy and frees the source slot. Ensures: content is unchanged except by append, and a newly allocated slot was never referenced by any block.
- **Constructs:** exec struct with enum-per-block state, learner-written wf with slot-ownership injectivity, free-slot search loop over Vec<bool>, ghost Seq content tags, Vec::set on enum entries
- **Milestones:**
  1. wf (learner writes): slot indices in range; used[g] <==> some block's state references g; no two blocks reference the same slot; content tags match the valid copy (Gpu and Evicting: gpu_mem; Remote and Fetching: rem_mem)
  2. find_free(used) -> Option<usize> with the not-found ==> all used postcondition
  3. evict + complete(Evicting) preserve wf and content
  4. fetch + complete(Fetching) preserve wf and content
- **Notes:** Distinct from Verus 16's on-GPU block table: the lesson is DMA-in-flight hazards, with no read, append or reuse of a source slot until its completion and no read of a destination before it. Policy frozen in the GOAL: an Evicting block counts as gone for readers (the serving scheduler stops using it once eviction is issued). Solution path (one line): with the wf from milestone 1, each op changes one block's entry plus one used bit, and injectivity is proved by cases on whether the other block equals b. Fallback if too long: fix 4 blocks, 2 GPU slots and 2 remote slots.

#### H125 · FaRM per-line versions make one READ consistent

`farm_line_versions` · hard · 1-1.5 h

- **Spec:** The object has L = 4 cache lines. The header line 0 holds (lock, full version ver, data); lines 1..3 hold (ver8 = version % 256, data), with frozen ghost true versions tv[i]. Writer steps: Lock, then WriteLine(i) in any order with (nv % 256, hist(nv, i)) where nv = ver + 1, then Commit (unlock, ver := nv, line-0 data := hist(nv, 0)). A single READ by the reader reads each line once, in any order interleaved with writer steps, and accepts iff the observed header is unlocked and every observed ver8 == observed header ver % 256. Frozen bound: while a read is active, Commit requires ver < read_start + 254 (fewer than 255 versions after the read starts). Prove: accepted ==> every observed line i has data == hist(v, i) for v = the observed header version.
- **Constructs:** interleaving spec state machine, ghost true-version mirrors, truncated-counter window argument, learner-found invariant over observed entries
- **Milestones:**
  1. inv part 1: every line i has data == hist(tv[i], i), ver8 == tv[i] % 256 and tv[i] in {ver, ver + 1}; tv[i] == ver when unlocked
  2. inv part 2: every observed entry records the tv it saw, with read_start <= observed tv <= current ver + 1 <= read_start + 255
  3. lemma_trunc_unique: |t1 - t2| < 256 && t1 % 256 == t2 % 256 ==> t1 == t2
  4. safety from inv + lemma_trunc_unique
- **Notes:** Builds on header_version_torn_read. Solution path (one line): each observed line's true version lies in [read_start, read_start + 255] and the header's in [read_start, read_start + 254]; equal low bits then force equal versions, and hence the hist data. lemma_trunc_unique verifies with an empty body (re-probed q4). Without the frozen bound an ABA wrap is possible, which the GOAL states as the reason for the bound. Distinct from Verus 20's double-read seqlock: here a single READ and truncated per-line versions.

#### H126 · Dateline virtual channels break the ring cycle

`dateline_ring_deadlock_free` · hard · 1-1.5 h

- **Spec:** A unidirectional ring of n >= 2 nodes with 2 VCs; a channel is (node i -> (i+1) % n, vc). `spec_route(n, s, d)` (s, d < n) is closed-form via Seq::new: for k < (d - s) % n the hop is from (s + k) % n, on vc 0 while s + k <= n - 1 and on vc 1 after crossing the dateline link (n-1 -> 0). `fn route(n: u32, s: u32, d: u32) -> (r: Vec<Chan>)` ensures `r@ == spec_route(n, s, d)`. A CDG edge (c1, c2) holds when exists s, d, k such that spec_route(n, s, d)[k] == c1 and [k+1] == c2. Prove acyclicity: for every p: Seq<Chan> with p.len() >= 2 and cdg_edge(p[k], p[k+1]) for all k + 1 < p.len(), p[0] != p.last().
- **Constructs:** closed-form route via Seq::new and %, exists in the CDG edge definition, learner-found rank function, induction along a path, explicit counterexample witness
- **Milestones:**
  1. rank (learner writes) + lemma_edge_increases: cdg_edge(c1, c2) ==> rank(c1) < rank(c2)
  2. lemma_path_increases: along a CDG path of length >= 2, rank(first) < rank(last), by induction
  3. lemma_one_vc_cycle: with a single VC and n >= 3 there is a CDG cycle (witness routes i -> i+2)
  4. exec route matches spec_route (loop with % and a crossed flag)
- **Notes:** Solution path (one line): rank(i, vc) = vc * n + i. Each in-route edge either stays on a VC with i increasing or crosses from (n-1, 0) to (0, 1), so induction along the path gives rank(p0) < rank(p0), a contradiction. It contrasts with xy_routing_mesh, where the rank is given. The witness milestone needs a small fuel/=~= chain like header_version_torn_read.

#### H164 · Ring all-reduce for every n

`ring_allreduce` · hard · 1-2 h

- **Spec:** Model: n >= 2 nodes on a unidirectional ring; buf[i][c]: int is node i's copy of chunk c; one step is all nodes exchanging one chunk at once, with no loss and no timing. Frozen: `spec fn back(i: int, k: int, n: int) -> int` (i - k wrapped into 0..n by one `if`, no `%`); `spec fn square(m: Seq<Seq<int>>, n: int) -> bool` (n rows of length n); `spec fn rs_step(buf, n, k)` (node i ADDS its predecessor back(i, 1, n)'s copy into chunk back(i, k + 1, n); all other chunks are kept); `spec fn rs(data, n, k: nat)` (the buffers after reduce-scatter steps 0..k-1); `spec fn ag_step(buf, n, k)` (node i OVERWRITES chunk back(i, k, n) with its predecessor's copy); `spec fn ag(buf, n, k: nat)`; `spec fn all_reduce(data, n) = ag(rs(data, n, (n - 1) as nat), n, (n - 1) as nat)`; and `spec fn col_sum(data: Seq<Seq<int>>, c: int, m: nat) -> int` (chunk c summed over nodes 0..m-1). The steps are written with nested `Seq::new`. One hole: `proof fn ring_all_reduce(data: Seq<Seq<int>>, n: int)` requires `2 <= n` and `square(data, n)`; ensures `square(all_reduce(data, n), n)` and `forall|i: int, c: int| 0 <= i < n && 0 <= c < n ==> #[trigger] all_reduce(data, n)[i][c] == col_sum(data, c, n as nat)`.
- **Constructs:** nested Seq::new step functions, learner-written window sum, induction on the step count with a quantified hypothesis, triggers at computed ring indices, window sum as a difference of prefix sums, two-phase composition, wraparound without `%` [R49]
- **Milestones:**
  1. spec fn window(data, n, c, i, k: nat) -> int (a hole, stub `0 // TODO`): chunk c summed over the k + 1 ranks i, i - 1, ..., i - k, going back round the ring
  2. proof fn lemma_reduced(data, n, k: nat): for k <= n - 1, rs(data, n, k) is square, node i's chunk back(i, k, n) is window(data, n, back(i, k, n), i, k), and every chunk back(i, t, n) with k < t < n still holds data[i]
  3. proof fn lemma_window_prefix(data, n, c, i, k: nat): the window as differences of col_sum, one ensures clause for k <= i (not wrapped) and one for i < k (wrapped); at k = n - 1 it is col_sum(data, c, n)
  4. proof fn lemma_gathered(data, buf, n, k: nat): for k <= n - 1, if every node i holds the full column sum in its chunk i + 1 (wrapped), then after k all-gather steps that chunk still holds it, and so does every chunk back(i, t, n) with t < k
- **Notes:** A spec-level hard: only the step functions, col_sum and the theorem are frozen. The window sum, the quantity in the reduce-scatter invariant, is the learner's; milestones 2 and 4 state the two phase invariants outside the spec, where the learner may change them. It is the general-n companion of Dafny 18/ring_allreduce (M222), which freezes the window sum and gives the reduce-scatter invariant proved, and it matches Lean 22/ring_allreduce_general_n (H192). Same schedule as both: step k writes chunk back(i, k + 1, n) in reduce-scatter and back(i, k, n) in all-gather. The per-entry ensures over arbitrary data rejects any partial sum, and the shape clause keeps the indices in range. It differs from 19/warp_xor_butterfly_allreduce (H131; a butterfly at a fixed width of 32, on lanes): here n is arbitrary and two phases compose. The topic's IB rules do not apply; GOAL opens with the `Model:` line above.
  - Probed: a full solution verifies at rlimit 10 and at the strict 5 (8 verified, about 100 lines outside the frozen part, the milestones included), with `fwd(i, k, n)` (i + k wrapped) as a helper. With the four milestones proved, the main theorem still fails with an empty body ("postcondition not satisfied"); with `window` left as 0, lemma_reduced and lemma_window_prefix fail.
  - Trap measured: lemma_window_prefix is one recursive call at (back(i, 1, n), k - 1), but the wrapped clause also needs `assert(col_sum(data, c, 0) == 0);` for the case i == 0; without it, "postcondition not satisfied" on the wrapped clause.
  - Index steps measured (without either: "assertion failed"): back(i, back(i, c, n), n) == c in the main theorem, and in lemma_gathered the case of step 0, where the chunk comes from the predecessor's reduced chunk (name buf[j][fwd(j, 1, n)] for j = back(i, 1, n)). Verus finds the other identities without an assert once each invariant has its own `assert forall`: back(back(i, 1, n), k - 1, n) == back(i, k, n), and back(i, n - 1, n) == fwd(i, 1, n) between the phases. All hold by linear case analysis, with no `%`.
  - Solution path: window and lemma_reduced (30-40 min), lemma_window_prefix (15 min), lemma_gathered (20-30 min, with step 0 as a separate case because it copies the reduced chunk), the composition (15 min).

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| state_machine! (use verus_state_machines_macros::state_machine;) | **no** | Re-ran p03_sm.rs under --no-cheating: 'error: external_body/assume_specification not allowed with --no-cheating', with the note 'this error originates in the macro `state_machine`'. Protocol models must be plain spec fns. |
| tokenized_state_machine! (use verus_state_machines_macros::tokenized_state_machine;) | **no** | Re-ran p04_tsm.rs: the same 'external_body/assume_specification not allowed with --no-cheating', originating in the macro `tokenized_state_machine`. |
| by (bit_vector): u32 mask equals mod 2^24 | yes | p01_psn.rs: `let q = p + 1; assert(q & 0xFF_FFFFu32 == q % 0x100_0000u32) by (bit_vector);` verified. Writing `(p + 1) & 0xFF_FFFFu32` inline fails with `no method named spec_bitand found for struct int` (spec + is int), so bind an exec local first. |
| spec `add` (wrapping) inside bit_vector with requires | yes | p11_e2.rs: `assert((add(p, k) & 0xFF_FFFFu32) == add(p, k) % 0x100_0000u32 && add(p, k) == p + k) by (bit_vector) requires p < 0x100_0000u32, k < 0x100_0000u32;` proves the lemma. The empty-body copy in the same file fails ('postcondition not satisfied'), so the easy problem is not automatic. |
| u32::wrapping_sub spec + vstd::arithmetic::div_mod | yes | `use vstd::arithmetic::div_mod::*;` worked. In p12_ack.rs, hw_dist computes `b.wrapping_sub(a) & 0xFF_FFFF`, proved with `vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(256, b as int - a as int, 0x100_0000)` inside `proof { }`. vstd lemma args with `as int` must be in ghost code. |
| SMT automation on literal-modulus facts (tier honesty, re-probed) | yes | q4_auto.rs: all of these verify with EMPTY bodies: the window lemma `0 <= s-e < 2^23 ==> ((s%M)-(e%M))%M == s-e` (M = 0x100_0000); uniqueness `s <= t < s+M && t%M == s%M ==> t == s`; trunc8 `-256 < t1-t2 < 256 && t1%256 == t2%256 ==> t1 == t2`; and win12 `0 <= lg-t <= 2048 && 1 <= b <= 64 ==> ((lg-(t+b))%4096 <= 2048 <==> t+b <= lg)`. These lemmas are therefore never the lesson of a problem. They are free milestones. |
| R_Key decode and access-flag test: >> and & bridged to / and % | yes | q4_auto.rs: `(rkey >> 8u32, rkey & 0xFFu32)` with ensures `/ 256`, `% 256` fails twice ('postcondition not satisfied'), and `flags & 2u8 != 0` vs `(flags/2)%2 == 1` fails. q5_bridge.rs: these pass with `assert(rkey >> 8u32 == rkey / 256) by (bit_vector); assert(rkey & 0xFFu32 == rkey % 256) by (bit_vector); assert((flags & 2u8 != 0) == ((flags / 2) % 2 == 1)) by (bit_vector);`, and `k.wrapping_add(1)` gives `(k + 1) % 256` automatically (6 verified). |
| Seq::map_values with a struct-building closure + match on enum pairs (qp_state_flush) | yes | q1_flush.rs: `ids.map_values(\|id: u64\| Cqe { wr_id: id, status: CqStatus::FlushErr })` in an open spec fn. The exec `match (from, to) { (_, QpState::Err) => true, ... _ => false }` ensures `b == allowed(from, to)`. A push loop with invariant `r@ == flushed(ids@.subrange(0, i as int))` and `=~=` proves `r@ == flushed(ids@)`: 9 verified. Trap: the trigger must be `(#[trigger] r@[k]).wr_id`, because `#[trigger] r@[k].wr_id == ...` failed the loop invariant. |
| `final(self)` must be dereferenced for whole-struct equality | yes | q3_sq.rs: `r is None ==> final(self) == old(self)` gives 'The result of `final` must be dereferenced (either explicitly, as in `*final(x)`...)'. `*final(self) == *old(self)` verifies. |
| Selective-signaling invariant strengthening (tier probe for sq_selective_signaling) | yes | q3_sq.rs: Sq {pi, ci, run, sig: Ghost<Set<nat>>, done: Ghost<nat>}. The public safe() says 'full ==> exists signaled j in [ci, pi)'. The strengthened wf adds `run <= 7 && (pi > run ==> sig.contains(pi - run - 1))`. post verifies (1 verified) with one witness assert. Without the witness proof: 'postcondition not satisfied' (q3b). With safe() alone as the invariant: 'assertion failed' (q3c). Both the strengthening and the witness are needed. |
| write_then_flag draft theorem is FALSE (single data slot) | yes | q2_wtf.rs: `draft_false` proves, via reveal_with_fuel(prog, 3), reveal_with_fuel(apply, 4) and a =~= chain on drop_last, that for data = [5, 7] and k = 3, m[F] == 1 but m[D] == 7 != 5. The fixed version (slot i per message, conclusion for all i <= j) fails with an empty body ('postcondition not satisfied'), so it is not automatic. |
| SWAR 4x16-bit lane add by (bit_vector) | yes | Re-ran p05_bits.rs (10 verified): per-lane `assert(lane(r, k) == lane_sum(a, b, k)) by (bit_vector) requires r == ((a & !H).wrapping_add(b & !H)) ^ ((a ^ b) & H);` for k = 0..3, then assert forall. p05b_wrong.rs (wrong formula) fails with 'requires not satisfied'. |
| #[verifier::type_invariant] + use_type_invariant + Ghost<nat> field/param, and the assignment-order trap | yes | Re-ran p06_struct.rs (6 verified). q6_tinv_order.rs, the same code with `self.limit = adv` assigned before `self.posted = Ghost(now_posted)`, fails with 'value may fail to meet its declared type invariant after assignment'. The trap is real. |
| Overflow error on naive bounds check (easy warm-up lesson) | yes | Re-ran p09_misc.rs: `base <= addr && addr + n <= base + len` gives 'possible arithmetic underflow/overflow'. `base <= addr && n <= len && addr - base <= len - n` verifies. The write_at copy loop, with 3 forall invariants and a subrange-concat =~=, verifies in the same file. |
| Cumulative ACK over 24-bit PSN with ghost unbounded counters (feasibility) | yes | Re-ran p12_ack.rs: 6 verified. It uses hw_dist plus two empty-body helper lemmas (window distance, uniqueness) and about 40 lines. The draft author reported that a monolithic version hit rlimit 10. |
| Existential counterexample over a concrete trace (fuel / by (compute)) | yes | Re-ran p07_witness.rs: 3 verified. The witness is seq![ReadLine(1), Write, ReadLine(0)], with reveal_with_fuel(run, 4) and a drop_last =~= chain. |
| CQ index split by (bit_vector) | yes | Re-ran p10_cq.rs: 5 verified. `assert(ci & 7 == ci % 8) by (bit_vector); assert((ci >> 3) & 1 == (ci / 8) % 2) by (bit_vector);`. |
| Seq/Map API for channel models | yes | p06_struct.rs: Seq::drop_first, Seq::remove, Map::empty().insert(1, 2), and Seq::flatten with reveal_with_fuel(Seq::flatten, 3) all verify. drop_last, take and push are used in q2_wtf.rs (verified). |
| vstd::atomic_ghost (use vstd::atomic_ghost::*;) | yes | Re-ran p08_atomic_ghost.rs under --no-cheating: 5 verified. It is available but not used in this topic. |

**Open questions for the topic pilot:**

- state_machine! and tokenized_state_machine! are rejected under --no-cheating ('external_body/assume_specification not allowed', re-probed). Should BUILD_SPEC §14 record that every Verus protocol topic uses plain spec-fn state machines?
- This topic's default channel is a lossy FIFO with no network duplication or reordering (one RC path), which departs from the BUILD_SPEC protocol default (lossy, duplicating, reordering multiset). Is this deviation acceptable for Verus 18, given that each GOAL states it?
- link_credits_12bit is the longest entry (about 2 h). The pilot should time it and fall back to lossless data packets or C = 256 if needed.
- kv_offload_rdma vs Verus 16's paged KV block table, and farm_line_versions / header_version_torn_read vs Verus 20's seqlock top of book: the coordinator should confirm the split. Here: DMA-in-flight hazards and per-line truncated versions in one READ. There: on-GPU tables and a classic double-read seqlock.
- Should gbn_exactly_once be a shared [Rnn] problem with Dafny 18 'RC Go-Back-N'?
- rkey_decode_and_rebind may run past 20 min with three parts. If it does, move lemma_stale to a fourth easy warm-up.
- Owner-bit convention for cq_owner_bit_ring: should the GOAL cite it as 'mlx5-like' or as a named abstract convention?

<details><summary>Reviewer's changes to the draft</summary>

- write_then_flag: the draft theorem was FALSE. With one data slot D, after 3 ops (data = [5, 7]) F == 1 but D == 7. Probe q2_wtf.rs proves this counterexample. Reshaped to per-message data slots, with the conclusion 'flag j+1 ==> every slot i <= j holds data[i]'. The fixed statement fails with an empty body, so the tier holds.
- sq_selective_signaling: the draft's guarantee was vague (an unstated 'never reuses slot'). Reshaped with a ghost Set of signaled indices and a `run` counter. A frozen public safe() includes a 'full queue holds a signaled WQE' existential, and the learner must write the inductive strengthening. Probed: the solution verifies, and both the missing witness and the unstrengthened invariant fail. Retitled to 'Selective signaling never stalls the send queue'.
- mtu_segmentation: dropped `count == ceil(len/mtu)` (nonlinear in a variable mtu, and implied by contiguity) and the reassembly lemma (it restated contiguity). The contiguity, full-packet and last-packet clauses still determine the output uniquely. Time is now 10-15 min.
- rkey_decode_and_rebind: made the flag semantics and wf precise (gens.len(), the base+len bound) and stated part (3) as a proof fn. Re-probed that the decode and flag bridges fail without bit_vector and pass with it, and that the u8 wrapping_add and stale-key modular facts are automatic.
- e2e_credits_type_invariant: the iff on ok needs a public limit accessor (the draft's probe exposed only sent/posted), so limit_spec is added. The no-RNR corollary is now a named proof fn that uses use_type_invariant. Re-probed the field-assignment-order trap.
- qp_state_flush: probed map_values with a struct closure, matching on enum pairs, and an exact `r@ == flushed(ids@)` loop (9 verified). Recorded the traps `(#[trigger] r@[k]).wr_id` and `*final(self) == *old(self)` (a bare `final(self) == old(self)` is a compile error).
- header_version_torn_read: required hist_a/hist_b to make different versions distinguishable, since otherwise 'inconsistent' is unsatisfiable.
- mtt_translation: added the frame < 2^52 and va+len bounds (overflow of mtt[k] + offset), n == 0 ==> None, and an explicit 'within one frame' clause. Restated the count bound as n/4096 + 2 to avoid a ceil.
- farm_line_versions: made the frozen bound a precondition on Commit (ver < read_start + 254) and fixed the milestone 2 range.
- dateline_ring_deadlock_free: made the CDG edge (exists s, d, k) and the acyclicity statement (paths of length >= 2 never return to their start) precise.
- kv_offload_rdma: froze the 'Evicting counts as gone for readers' policy in the notes and specified the None cases of evict/fetch.
- Reordered the mediums so that simpler struct problems (e2e credits, QP states) come before the ring and PSN problems.
- features_checked: re-ran the state_machine!/tokenized_state_machine! rejection, type_invariant, SWAR, the cumulative ACK, the witness trace, the CQ split, the overflow warm-up and atomic_ghost. Added new probes q1-q6 (map_values/struct closures, the final-deref rule, the write_then_flag counterexample, selective-signaling strengthening, empty-body modular lemmas including win12 and trunc8, and the bit_vector flag/decode bridges).
- modeling_rules: recorded the deliberate FIFO-channel deviation from the BUILD_SPEC protocol default and the 'no stall as a state invariant' phrasing. Pruned the open questions that are now settled.
- No duplicates were found against verus/INDEX.md: the generic ring buffer H04 differs from the CQ owner-bit ring, and the type-invariant mediums differ from M30. Counts: 3 easy, 12 medium, 7 hard, which meets the target, and no existing problems are absorbed.

</details>
