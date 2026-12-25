// H121 | Go-Back-N delivers an ordered prefix and never acknowledges a missing WRITE | 1-1.5 h | spec-level state machine with a Step enum, lossy FIFO channels as Seq, learner-found inductive invariant, counterexample to induction, forall over channel contents, take and push extensionality, PSN uniqueness under a lifetime bound, match on the step, induction over a behavior, milestones
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC transport only (verbs RDMA WRITE, RDMA READ, SEND,
//   8-byte atomics); this problem is Go-Back-N retransmission of single-packet RDMA WRITEs on one
//   RC connection, as a state machine at spec level (there is no exec code). A state
//   st: GbnState has three parts.
//   Requester: posted holds the payloads of the WRITEs posted so far (WRITE k carries posted[k],
//   k counted from 0); nxt is the number of the next WRITE to send and una the number of the
//   oldest unacknowledged one; isn is the initial PSN (packet sequence number, 24 bits), and
//   WRITE k travels with the PSN psn_add(isn, k) = (isn + k) mod 2^24.
//   Channels: fwd holds the packets in flight to the responder (the head is fwd[0]). A packet
//   p: Pkt has p.psn, p.data and p.num, the true number of the WRITE it carries, which is there
//   for the proof: no step reads it. back holds the ACKs in flight to the requester, each the
//   number of the WRITE the responder expects next (a model choice, as in TCP: a real IB ACK
//   carries the PSN of the last packet it acknowledges, one less than the expected PSN).
//   Responder: epsn is the number of the WRITE it expects next (its 24-bit register holds
//   psn_add(isn, epsn)), and delivered holds the payloads it has placed in memory, in order.
//   init: nothing posted, sent, in flight or placed; nxt == una == epsn == 0; isn < 2^24.
//   A Step is one of: Post(v), a new WRITE with payload v (fewer than 2^24 in all, so no PSN is
//   used twice); Send, WRITE nxt's packet onto fwd, then nxt + 1; Timeout, go back: nxt := una;
//   DropFwd(i) and DropBack(i), a channel loses its entry at index i; Recv, the responder takes
//   fwd's head: if its psn is psn_add(isn, epsn) it places the data and does epsn + 1, otherwise
//   (a retransmitted duplicate, or a packet after a lost one) it discards it; either way it then
//   sends an ACK of its new epsn; RecvAck, the requester takes back's head a and sets una to
//   max(una, a).
//   Both channels are FIFO and may lose an entry anywhere; they never duplicate or reorder, so a
//   duplicate comes only from Timeout. An ACK carries a WRITE number already decoded from its 24
//   bits (decoding is M224's subject), and a NAK (IB's reply to a gap, which carries the
//   expected PSN) is an ACK here (Timeout covers its go-back).
//   safety(st): delivered is posted's first delivered.len() payloads, in order (no WRITE placed
//   twice, none skipped, none corrupted), and una <= delivered.len() (a WRITE the requester
//   considers acknowledged has been placed). With both, each acknowledged WRITE is placed exactly
//   once. Nothing says that a WRITE is ever placed: Send, DropFwd and Timeout can repeat forever.
//   behavior_safe: every state of every behavior is safe (is_behavior: bh[0] satisfies
//   init, and steps[k] is a step from bh[k] to bh[k + 1]). safety is not inductive: you write
//   the invariant inv (its body is the hole). The five MILESTONEs are its three obligations
//   (init_inv; step_preserves, with its Recv case recv_preserves; inv_safe) and the induction
//   inv_at.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W3: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv and behavior_safe below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// the PSN k packets after p, in 24 bits
spec fn psn_add(p: int, k: int) -> int {
    (p + k) % 0x100_0000
}

// num: the true number of the WRITE this packet carries (for the proof; no step reads it)
pub struct Pkt {
    pub psn: int,
    pub num: nat,
    pub data: int,
}

pub struct GbnState {
    pub posted: Seq<int>,
    pub isn: nat,
    pub nxt: nat,
    pub una: nat,
    pub fwd: Seq<Pkt>,
    pub back: Seq<nat>,
    pub epsn: nat,
    pub delivered: Seq<int>,
}

pub enum Step {
    Post(int),
    Send,
    Timeout,
    DropFwd(int),
    DropBack(int),
    Recv,
    RecvAck,
}

spec fn init(st: GbnState) -> bool {
    &&& st.posted == Seq::<int>::empty()
    &&& st.isn < 0x100_0000
    &&& st.nxt == 0
    &&& st.una == 0
    &&& st.fwd == Seq::<Pkt>::empty()
    &&& st.back == Seq::<nat>::empty()
    &&& st.epsn == 0
    &&& st.delivered == Seq::<int>::empty()
}

spec fn post(st: GbnState, st2: GbnState, v: int) -> bool {
    &&& st.posted.len() + 1 < 0x100_0000
    &&& st2 == GbnState { posted: st.posted.push(v), ..st }
}

spec fn send(st: GbnState, st2: GbnState) -> bool {
    &&& st.nxt < st.posted.len()
    &&& st2 == GbnState {
        fwd: st.fwd.push(
            Pkt { psn: psn_add(st.isn as int, st.nxt as int), num: st.nxt, data: st.posted[st.nxt as int] },
        ),
        nxt: st.nxt + 1,
        ..st
    }
}

spec fn timeout(st: GbnState, st2: GbnState) -> bool {
    st2 == GbnState { nxt: st.una, ..st }
}

spec fn drop_fwd(st: GbnState, st2: GbnState, i: int) -> bool {
    &&& 0 <= i < st.fwd.len()
    &&& st2 == GbnState { fwd: st.fwd.remove(i), ..st }
}

spec fn drop_back(st: GbnState, st2: GbnState, i: int) -> bool {
    &&& 0 <= i < st.back.len()
    &&& st2 == GbnState { back: st.back.remove(i), ..st }
}

spec fn recv(st: GbnState, st2: GbnState) -> bool {
    &&& st.fwd.len() > 0
    &&& if st.fwd[0].psn == psn_add(st.isn as int, st.epsn as int) {
        st2 == GbnState {
            fwd: st.fwd.drop_first(),
            epsn: st.epsn + 1,
            delivered: st.delivered.push(st.fwd[0].data),
            back: st.back.push(st.epsn + 1),
            ..st
        }
    } else {
        st2 == GbnState { fwd: st.fwd.drop_first(), back: st.back.push(st.epsn), ..st }
    }
}

spec fn recv_ack(st: GbnState, st2: GbnState) -> bool {
    &&& st.back.len() > 0
    &&& st2 == GbnState {
        back: st.back.drop_first(),
        una: if st.back[0] > st.una { st.back[0] } else { st.una },
        ..st
    }
}

spec fn next_step(st: GbnState, st2: GbnState, step: Step) -> bool {
    match step {
        Step::Post(v) => post(st, st2, v),
        Step::Send => send(st, st2),
        Step::Timeout => timeout(st, st2),
        Step::DropFwd(i) => drop_fwd(st, st2, i),
        Step::DropBack(i) => drop_back(st, st2, i),
        Step::Recv => recv(st, st2),
        Step::RecvAck => recv_ack(st, st2),
    }
}

// steps[k] is the step from bh[k] to bh[k + 1]
spec fn is_behavior(bh: Seq<GbnState>, steps: Seq<Step>) -> bool {
    &&& bh.len() >= 1
    &&& steps.len() == bh.len() - 1
    &&& init(bh[0])
    &&& forall|k: int| 0 <= k < steps.len() ==> next_step(bh[k], bh[k + 1], #[trigger] steps[k])
}

spec fn safety(st: GbnState) -> bool {
    // in order, no duplicate, no gap, no corruption
    &&& st.delivered.len() <= st.posted.len()
    &&& st.delivered == st.posted.take(st.delivered.len() as int)
    // an acknowledged WRITE has been placed
    &&& st.una <= st.delivered.len()
}
// END SPEC

/* SKELETON · inv
  inv is yours: the facts that keep safety true through every step. Write one conjunct per
  line, with a comment naming its role. Find them by counterexamples to induction (R1): start
  with inv = safety(st), write the milestones, and read what fails. A ✘ line under a failing
  `ensures inv(st2)`, or an assert of yours that fails although the step is right, points to a
  state your inv allows but no behavior reaches. Ask which fact about the old state rules that
  state out, add it, and repeat. The solution has four groups of conjuncts; their roles are
  below, the formulas are yours:
    1. the lifetime bound: what the frozen Post guard keeps true of posted. Recv compares
       PSNs, not WRITE numbers, and this is what makes a matching PSN name one WRITE.       R5
    2. the responder (two conjuncts): how far epsn can be, and what delivered is, both in
       terms of posted and epsn. safety's first two lines must follow from them.        R2, R3
    3. the packets: every packet in fwd is a faithful copy of the WRITE it numbers (three
       facts, about num, data and psn). One forall over the indices of fwd: Send adds a
       packet that satisfies it, and Recv and DropFwd keep it with no help.                 R4
    4. the ACK side (two conjuncts): a bound on every ACK in back, and the same bound on
       una, so that RecvAck cannot move una past what was placed.                           R4
  Each holds at init. Checkpoints, with every other body from the solution. inv = safety(st)
  alone: "postcondition not satisfied" on `ensures inv(st2)` in recv_preserves and in
  step_preserves, each beside "assertion failed" on that milestone's =~= assert. Without the
  lifetime bound: "assertion failed" on recv_preserves's =~= assert and "postcondition not
  satisfied" on its ensures (the head is no longer known to be WRITE epsn). Without the
  packet's psn fact: the same. Without its num fact: the same, and step_preserves fails too
  ("postcondition not satisfied", ✘ on the data fact: a Post could change the entry of posted
  that num points at). Without its data fact: "assertion failed" on that =~= assert only.
  Without the bound on epsn: "assertion failed" on both =~= asserts and on behavior_safe's
  assert forall, and "postcondition not satisfied" in inv_safe. Without the bound on the ACKs
  in back: "postcondition not satisfied" in step_preserves, ✘ on the bound on una (RecvAck
  moves una up to an ACK). Without the bound on una: "postcondition not satisfied" in inv_safe
  and "assertion failed" on behavior_safe's assert forall, ✘
  `old(st).una <= old(st).delivered.len()`. A "not all errors may have been reported" note
  beside these is harmless.
*/
spec fn inv(st: GbnState) -> bool {
    // the lifetime bound: fewer than 2^24 WRITEs, so a PSN names one WRITE
    &&& st.posted.len() < 0x100_0000
    // the responder: what it placed is the first epsn WRITEs posted
    &&& st.epsn <= st.posted.len()
    &&& st.delivered == st.posted.take(st.epsn as int)
    // every packet in flight is a faithful copy of the WRITE it numbers
    &&& forall|i: int| 0 <= i < st.fwd.len() ==> {
        let p = #[trigger] st.fwd[i];
        &&& p.num < st.posted.len()
        &&& p.data == st.posted[p.num as int]
        &&& p.psn == psn_add(st.isn as int, p.num as int)
    }
    // every ACK in flight, and una, acknowledge only placed WRITEs
    &&& forall|i: int| 0 <= i < st.back.len() ==> #[trigger] st.back[i] <= st.epsn
    &&& st.una <= st.epsn
}

// MILESTONE (optional: change or delete)
// Obligation 1: every initial state satisfies inv.
proof fn init_inv(st: GbnState)
    requires
        init(st),
    ensures
        inv(st),
{
    // WHY: take(0) and the empty sequence are equal only entry by entry
    assert(st.posted.take(0) =~= st.delivered);
}

// MILESTONE (optional: change or delete)
// The step that places data: Recv keeps inv.
proof fn recv_preserves(st: GbnState, st2: GbnState)
    requires
        inv(st),
        recv(st, st2),
    ensures
        inv(st2),
{
    if st.fwd[0].psn == psn_add(st.isn as int, st.epsn as int) {
        // WHY: the head's PSN is epsn's and both numbers are < 2^24, so the head is WRITE epsn;
        // one more placed payload is one more entry of the posted prefix
        assert(st.posted.take(st.epsn as int + 1) =~= st.delivered.push(st.fwd[0].data));
    }
}

// MILESTONE (optional: change or delete)
// Obligation 2: every step keeps inv.
proof fn step_preserves(st: GbnState, st2: GbnState, step: Step)
    requires
        inv(st),
        next_step(st, st2, step),
    ensures
        inv(st2),
{
    match step {
        Step::Post(v) => {
            // WHY: a push at the end leaves the first epsn entries as they were
            assert(st2.posted.take(st.epsn as int) =~= st.posted.take(st.epsn as int));
        },
        Step::Recv => recv_preserves(st, st2),
        _ => {},
    }
}

// MILESTONE (optional: change or delete)
// Obligation 3: inv implies safety.
proof fn inv_safe(st: GbnState)
    requires
        inv(st),
    ensures
        safety(st),
{
}

// MILESTONE (optional: change or delete)
// The induction: inv holds at every state of a behavior.
proof fn inv_at(bh: Seq<GbnState>, steps: Seq<Step>, k: int)
    requires
        is_behavior(bh, steps),
        0 <= k < bh.len(),
    ensures
        inv(bh[k]),
    decreases k,
{
    if k == 0 {
        init_inv(bh[0]);
    } else {
        inv_at(bh, steps, k - 1);
        step_preserves(bh[k - 1], bh[k], steps[k - 1]);
    }
}

/* SKELETON · behavior_safe
  The milestones above, from the bottom up; behavior_safe itself is then one line.
  1. inv_at(bh, steps, k): induction on k (R6). k == 0: bh[0] is an initial state, so call
     init_inv. k > 0: call inv_at at k - 1 (the induction hypothesis), then step_preserves on
     bh[k - 1], bh[k] and steps[k - 1].                                                    W3
  2. init_inv: delivered is empty and epsn is 0, but that the empty sequence is posted's
     prefix of length 0 is known only entry by entry: one =~= assert.                  R2, W3
  3. step_preserves: match on the step (W1). Two arms need something; the other five keep inv
     with no help (the channel facts of R4; Timeout changes only nxt).
       Post(v): posted grows at its end. Assert, with =~=, that its prefix of length epsn
         did not change.                                                                   R3
       Recv: call recv_preserves.                                                          W1
  4. recv_preserves: split as recv does, on whether the head's psn is psn_add(isn, epsn).
     If it is, the head is WRITE epsn (W2: inv's packet facts and the lifetime bound give
     that with no help), so delivered grows by posted[epsn]. Assert, with =~=, that posted's
     prefix of length epsn + 1 is delivered with the head's data pushed. If not, nothing is
     placed and nothing is needed.                                                     R2, W2
  5. inv_safe: nothing, once inv holds the groups of inv's SKELETON (the verifier unfolds
     inv), so behavior_safe need not even call it.
  6. behavior_safe: an assert forall over k whose by block calls inv_at.                   W3
  Checkpoints, each a step deleted from the solution. behavior_safe's empty body:
  "postcondition not satisfied", with ✘ under all three parts of safety. inv_at without the
  init_inv call: "postcondition not satisfied" on `ensures inv(bh[k])`, ✘ on the delivered
  conjunct (Verus prints s.take(n) as s.subrange(0, n)). inv_at without the call at k - 1:
  "precondition not satisfied" at the step_preserves call, ✘ `inv(tmp%)`. Without the
  step_preserves call: "postcondition not satisfied", ✘ under most conjuncts. init_inv
  without its assert, step_preserves without the Post assert or without the recv_preserves
  call, and recv_preserves without its assert: each "postcondition not satisfied" on its
  `ensures inv(…)`, ✘ on the delivered conjunct only. Try each on a copy with
  tools/check-file <copy>.
*/
// BEGIN SPEC
proof fn behavior_safe(bh: Seq<GbnState>, steps: Seq<Step>)
    requires
        is_behavior(bh, steps),
    ensures
        forall|k: int| 0 <= k < bh.len() ==> safety(#[trigger] bh[k]),
// END SPEC
{
    assert forall|k: int| 0 <= k < bh.len() implies safety(#[trigger] bh[k]) by {
        inv_at(bh, steps, k);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start from inv = safety(st) and let the milestones tell you what is missing (R1). The
    proofs are short: an =~= assert wherever a prefix of posted meets delivered (R2, R3), a
    match on the step (W1), and an induction over the behavior (R6, W3). That Recv's head is
    the expected WRITE needs no proof once inv has the right facts (W2).
H2. inv: posted.len() < 2^24; epsn <= posted.len(); delivered == posted.take(epsn); for every
    index of fwd, the packet's num < posted.len(), its data == posted[num] and its
    psn == psn_add(isn, num); every ACK in back is <= epsn; una <= epsn. init_inv: one =~=
    between posted.take(0) and delivered. step_preserves: match step; Post(v) asserts that
    posted's prefix of length epsn is unchanged, Recv calls recv_preserves, the rest is {}.
H3. the packet conjunct: forall|i: int| 0 <= i < st.fwd.len() ==> {
        let p = #[trigger] st.fwd[i];
        &&& p.num < st.posted.len() &&& p.data == st.posted[p.num as int]
        &&& p.psn == psn_add(st.isn as int, p.num as int) }
    recv_preserves: if st.fwd[0].psn == psn_add(st.isn as int, st.epsn as int) {
        assert(st.posted.take(st.epsn as int + 1) =~= st.delivered.push(st.fwd[0].data)); }
    Post arm: assert(st2.posted.take(st.epsn as int) =~= st.posted.take(st.epsn as int));
    inv_at: if k == 0 { init_inv(bh[0]); } else { inv_at(bh, steps, k - 1);
        step_preserves(bh[k - 1], bh[k], steps[k - 1]); }
    behavior_safe: assert forall|k: int| 0 <= k < bh.len() implies safety(#[trigger] bh[k])
        by { inv_at(bh, steps, k); }
*/
