// H123 | Link-level credits with 12-bit FCTBS/FCCL | 1.5-2 h | spec-level state machine, lossy FIFO links as Seq, 12-bit registers with unbounded ghost mirrors, mod-4096 window test, pairwise send-order invariant, inductive invariant design, induction with a moving bound, case split on the step (rlimit), induction over a behavior, milestones [R47]
// GOAL
//   Model: InfiniBand Architecture Vol 1, link layer only (below every transport service, so no
//   queue pairs); this problem is the link's credit-based flow control, reduced to one virtual
//   lane, 64-byte blocks, a receive buffer of C = 1024 blocks and data packets of 1 to 64 blocks,
//   as a spec-level state machine (no exec code). The sender keeps two 12-bit registers (values
//   0..4095): fctbs (FCTBS, the blocks sent so far mod 4096) and fccl (FCCL, the last credit
//   limit it received). It may send b blocks only if (fccl - (fctbs + b)) % 4096 <= 2048. The
//   receiver keeps the 12-bit abr (ABR, the adjusted blocks received) and buf, the blocks in its
//   buffer. It takes every data packet without a check, and advertises the limit
//   FCCL = (abr + C - buf) % 4096. Each register x has an unbounded ghost mirror x_g (fctbs_g,
//   fccl_g, abr_g), which the steps update alongside it.
//   The forward link fwd carries Data packets (b blocks) and Fc packets (the sender's fctbs: on
//   arrival the receiver resyncs abr := fctbs, which recovers the credit of lost data). Each
//   forward packet also carries a ghost fctbs_g: the sender's fctbs_g right after it left. The
//   back link carries Credit updates (an fccl and its ghost fccl_g). Channel model: each link is
//   a FIFO Seq, head first, that may lose a packet at any position (LoseFwd, LoseBack), with no
//   duplication and no reordering. Drain(k) frees k buffer blocks. init: every register, mirror
//   and buf is 0 and both links are empty, so the sender waits for a first Credit.
//   safety (credit conservation): buf + inflight(fwd) <= C, where inflight adds up the data
//   blocks on the forward link. So buf <= C: the buffer never overflows, whatever arrives.
//   Prove behavior_safe: every state of every behavior is safe (is_behavior: bh starts at init,
//   and steps[k] is the step from bh[k] to bh[k + 1]).
//   safety is not inductive: you write the invariant inv (its body is the hole). The milestones
//   are inv ==> safety, each step keeps inv, and inv holds at every state of a behavior.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes). H108's entries (a state machine as spec fns,
//   counterexamples to induction, induction over a behavior) are assumed.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The invariant and the proof below each have a SKELETON: the order in which those entries
//   are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// A packet on the forward link. Data carries `blocks` 64-byte blocks of payload; Fc is a
// flow-control packet carrying the sender's 12-bit fctbs. Ghost: fctbs_g is the sender's
// unbounded block total right after the packet left (for Fc: the mirror of its fctbs).
pub enum Pkt {
    Data { blocks: nat, fctbs_g: int },
    Fc { fctbs: int, fctbs_g: int },
}

// A flow-control update on the back link: the receiver's 12-bit fccl and its ghost mirror.
pub struct Credit {
    pub fccl: int,
    pub fccl_g: int,
}

pub struct LinkState {
    // sender: 12-bit registers, then their ghost unbounded mirrors
    pub fctbs: int,
    pub fccl: int,
    pub fctbs_g: int,
    pub fccl_g: int,
    // receiver: 12-bit ABR, blocks in the receive buffer, ghost mirror of ABR
    pub abr: int,
    pub buf: int,
    pub abr_g: int,
    // the two links, head (oldest) first
    pub fwd: Seq<Pkt>,
    pub back: Seq<Credit>,
}

pub enum Step {
    SendData(nat),
    SendFc,
    Recv,
    Drain(nat),
    SendCredit,
    RecvCredit,
    LoseFwd(int),
    LoseBack(int),
}

spec fn init(st: LinkState) -> bool {
    &&& st.fctbs == 0 && st.fccl == 0 && st.fctbs_g == 0 && st.fccl_g == 0
    &&& st.abr == 0 && st.buf == 0 && st.abr_g == 0
    &&& st.fwd == Seq::<Pkt>::empty()
    &&& st.back == Seq::<Credit>::empty()
}

// the sender may send b blocks only if the 12-bit test passes
spec fn send_data(st: LinkState, st2: LinkState, b: nat) -> bool {
    &&& 1 <= b <= 64
    &&& (st.fccl - (st.fctbs + b)) % 4096 <= 2048
    &&& st2 == LinkState {
        fctbs: (st.fctbs + b) % 4096,
        fctbs_g: st.fctbs_g + b,
        fwd: st.fwd.push(Pkt::Data { blocks: b, fctbs_g: st.fctbs_g + b }),
        ..st
    }
}

spec fn send_fc(st: LinkState, st2: LinkState) -> bool {
    st2 == LinkState { fwd: st.fwd.push(Pkt::Fc { fctbs: st.fctbs, fctbs_g: st.fctbs_g }), ..st }
}

// the receiver takes the head packet; Data goes into the buffer with no check, Fc resyncs ABR
spec fn recv(st: LinkState, st2: LinkState) -> bool {
    &&& st.fwd.len() > 0
    &&& match st.fwd[0] {
        Pkt::Data { blocks, .. } => st2 == LinkState {
            abr: (st.abr + blocks) % 4096,
            buf: st.buf + blocks,
            abr_g: st.abr_g + blocks,
            fwd: st.fwd.drop_first(),
            ..st
        },
        Pkt::Fc { fctbs, fctbs_g } => st2 == LinkState {
            abr: fctbs,
            abr_g: fctbs_g,
            fwd: st.fwd.drop_first(),
            ..st
        },
    }
}

// the receiver's consumer frees k buffer blocks
spec fn drain(st: LinkState, st2: LinkState, k: nat) -> bool {
    &&& 1 <= k <= st.buf
    &&& st2 == LinkState { buf: st.buf - k, ..st }
}

// the receiver advertises FCCL = ABR + free blocks (mod 4096)
spec fn send_credit(st: LinkState, st2: LinkState) -> bool {
    st2 == LinkState {
        back: st.back.push(
            Credit { fccl: (st.abr + 1024 - st.buf) % 4096, fccl_g: st.abr_g + 1024 - st.buf },
        ),
        ..st
    }
}

spec fn recv_credit(st: LinkState, st2: LinkState) -> bool {
    &&& st.back.len() > 0
    &&& st2 == LinkState {
        fccl: st.back[0].fccl,
        fccl_g: st.back[0].fccl_g,
        back: st.back.drop_first(),
        ..st
    }
}

// either link may lose any packet
spec fn lose_fwd(st: LinkState, st2: LinkState, i: int) -> bool {
    &&& 0 <= i < st.fwd.len()
    &&& st2 == LinkState { fwd: st.fwd.remove(i), ..st }
}

spec fn lose_back(st: LinkState, st2: LinkState, i: int) -> bool {
    &&& 0 <= i < st.back.len()
    &&& st2 == LinkState { back: st.back.remove(i), ..st }
}

spec fn next_step(st: LinkState, st2: LinkState, step: Step) -> bool {
    match step {
        Step::SendData(b) => send_data(st, st2, b),
        Step::SendFc => send_fc(st, st2),
        Step::Recv => recv(st, st2),
        Step::Drain(k) => drain(st, st2, k),
        Step::SendCredit => send_credit(st, st2),
        Step::RecvCredit => recv_credit(st, st2),
        Step::LoseFwd(i) => lose_fwd(st, st2, i),
        Step::LoseBack(i) => lose_back(st, st2, i),
    }
}

// steps[k] is the step from bh[k] to bh[k + 1]
spec fn is_behavior(bh: Seq<LinkState>, steps: Seq<Step>) -> bool {
    &&& bh.len() >= 1
    &&& steps.len() == bh.len() - 1
    &&& init(bh[0])
    &&& forall|k: int| 0 <= k < steps.len() ==> next_step(bh[k], bh[k + 1], #[trigger] steps[k])
}

spec fn data_blocks(p: Pkt) -> int {
    match p {
        Pkt::Data { blocks, .. } => blocks as int,
        Pkt::Fc { .. } => 0,
    }
}

// the data blocks on the forward link
spec fn inflight(s: Seq<Pkt>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { data_blocks(s[0]) + inflight(s.drop_first()) }
}

// credit conservation: the buffer plus everything still on the way fits in C = 1024 blocks
spec fn safety(st: LinkState) -> bool {
    st.buf + inflight(st.fwd) <= 1024
}
// END SPEC

/* SKELETON · inv
  inv is yours: the facts that make every step safe, each kept by every step. Leave safety out
  of it: inv_safe derives safety from inv (step 1 of behavior_safe's SKELETON). safety, or any
  fact about inflight, in inv is broken by SendData, SendFc and LoseFwd, because inflight peels
  the HEAD of fwd and says nothing about fwd.push(..) or fwd.remove(i) without an induction.
  Find inv by counterexamples to induction (R1). Start with inv = true, and write the milestones
  and the step lemmas first (behavior_safe's SKELETON). At that point every step lemma passes:
  only inv_safe fails, with "precondition not satisfied" at its call of your helper lemma and
  "postcondition not satisfied" on `safety(st)` (the note "not all errors may have been
  reported" is harmless). Give inv what the helper's requires ask for:
  inv_safe then fails on `safety(st)` alone, until inv also links the sender's count to the
  receiver's room. From there the step lemmas fail ("postcondition not satisfied" on
  `ensures inv(st2)`, SendData's and RecvCredit's first). Each ✘ line names a part of inv that a
  step breaks, from a state your inv allows but no behavior reaches: rule that state out with a
  new conjunct, and repeat. Spec fns of your own (outside the BEGIN/END SPEC regions) are fine
  for naming parts of a packet or of inv. The solution's conjuncts play five roles (the
  formulas are yours; H2 gives their shapes):
    1. the 12-bit registers agree with their ghost mirrors.                                 R2
    2. who is ahead of whom among the ghost counts at the two ends; one part is what lets the
       12-bit send test be trusted.                                                         R3
    3. the receiver keeps its promises: the limit the sender holds is one the receiver can
       still honor.
    4. the forward link in send order: what each packet still on the way promises, so that Recv
       (of a Data or an Fc) keeps roles 2 and 3 and the helper lemma gets its requires; one of
       these facts is about pairs of packets.                                               R4
    5. the back link in send order: what each Credit still on the way promises, so that
       RecvCredit keeps roles 1 to 3; here too one fact is about pairs (of Credits: an older
       one never promises more than a newer one), or the limit RecvCredit installs could
       exceed what a Credit behind it promises.                                             R4
  init satisfies all of them, so inv_at needs no proof for k == 0.
  Checkpoints, with every other body from the solution. inv = safety(st): "precondition not
  satisfied" where inv_safe calls the helper lemma, and "postcondition not satisfied" on
  `ensures inv(st2)` in the SendData, SendFc and LoseFwd lemmas (summary: 4 errors).
  Without role 1: "postcondition not satisfied" on `ensures inv(st2)` in the SendData lemma
  (✘ on a role 2 conjunct: the 12-bit test says nothing about the ghost counts), in SendFc's
  (✘ on the Fc mirror in role 4) and in SendCredit's (✘ on the Credit mirror in role 5).
  Without role 2's "the sender is not past its limit", every step still keeps inv, but inv no
  longer gives safety: "postcondition not satisfied" on `safety(st)` in inv_safe, and nothing
  else. Without role 3: the same in inv_safe, and in SendCredit's lemma. Without role 4's
  pairwise fact: Recv's lemma fails (an Fc moves abr_g up, and the packets behind it must still
  fit above it), and inv_safe's call of the helper gives "precondition not satisfied". Without
  role 5: "postcondition not satisfied" in RecvCredit's lemma, with ✘ on the fccl mirror and on
  two comparisons with `old(st2).fccl_g`. Without role 5's pairwise fact only: the same error in
  RecvCredit's lemma, with one ✘, on `old(st2).fccl_g <= old(st2).back.index(i).fccl_g`
  (printed as `tmp%% <= tmp%%` in the per-Credit conjunct).
  A ✘ line that reads only `tmp%% <= tmp%%` is a chained comparison (a <= b <= c) that failed.
*/
// the ghost fctbs_g of a forward packet
spec fn stamp(p: Pkt) -> int {
    match p {
        Pkt::Data { fctbs_g, .. } => fctbs_g,
        Pkt::Fc { fctbs_g, .. } => fctbs_g,
    }
}

// an Fc's 12-bit fctbs mirrors its ghost fctbs_g
spec fn mirrored(p: Pkt) -> bool {
    match p {
        Pkt::Data { .. } => true,
        Pkt::Fc { fctbs, fctbs_g } => fctbs == fctbs_g % 4096,
    }
}

spec fn inv(st: LinkState) -> bool {
    // 1. mirrors
    &&& st.fctbs == st.fctbs_g % 4096
    &&& st.fccl == st.fccl_g % 4096
    &&& st.abr == st.abr_g % 4096
    // 2. who is ahead of whom
    &&& st.abr_g <= st.fctbs_g
    // WHY: the link from fctbs_g to the receiver's room that inv_safe needs; no step lemma
    // fails without it, and SendData keeps it only through the 12-bit test (R3)
    &&& st.fctbs_g <= st.fccl_g
    // 3. the receiver keeps its promises
    &&& st.fccl_g <= st.abr_g + 1024 - st.buf
    // 4. the forward link in send order
    &&& forall|i: int| 0 <= i < st.fwd.len() ==> mirrored(#[trigger] st.fwd[i])
        && st.abr_g + data_blocks(st.fwd[i]) <= stamp(st.fwd[i]) <= st.fctbs_g
    // WHY: pairwise, not just per packet: after an Fc resyncs abr_g to its stamp, the packets
    // behind it still need room for their blocks above the new abr_g
    &&& forall|i: int, j: int| 0 <= i < j < st.fwd.len()
        ==> stamp(#[trigger] st.fwd[i]) + data_blocks(#[trigger] st.fwd[j]) <= stamp(st.fwd[j])
    // 5. the back link in send order
    &&& forall|i: int| 0 <= i < st.back.len() ==> (#[trigger] st.back[i]).fccl == st.back[i].fccl_g % 4096
        && st.fccl_g <= st.back[i].fccl_g <= st.abr_g + 1024 - st.buf
    &&& forall|i: int, j: int| 0 <= i < j < st.back.len()
        ==> (#[trigger] st.back[i]).fccl_g <= (#[trigger] st.back[j]).fccl_g
}

// role 4 over any packet sequence bounds its data blocks
proof fn lemma_send_order(s: Seq<Pkt>, lo: int, hi: int)
    requires
        lo <= hi,
        forall|i: int| 0 <= i < s.len() ==> lo + data_blocks(#[trigger] s[i]) <= stamp(s[i]) <= hi,
        forall|i: int, j: int| 0 <= i < j < s.len()
            ==> stamp(#[trigger] s[i]) + data_blocks(#[trigger] s[j]) <= stamp(s[j]),
    ensures
        lo + inflight(s) <= hi,
    decreases s.len(),
{
    if s.len() > 0 {
        // WHY: the bound moves to the head's stamp; at lo the hypothesis is too weak by the
        // head's blocks
        lemma_send_order(s.drop_first(), stamp(s[0]), hi);
    }
}

proof fn send_data_keeps(st: LinkState, st2: LinkState, b: nat)
    requires
        inv(st),
        send_data(st, st2, b),
    ensures
        inv(st2),
{
}

proof fn send_fc_keeps(st: LinkState, st2: LinkState)
    requires
        inv(st),
        send_fc(st, st2),
    ensures
        inv(st2),
{
}

proof fn recv_keeps(st: LinkState, st2: LinkState)
    requires
        inv(st),
        recv(st, st2),
    ensures
        inv(st2),
{
}

proof fn drain_keeps(st: LinkState, st2: LinkState, k: nat)
    requires
        inv(st),
        drain(st, st2, k),
    ensures
        inv(st2),
{
}

proof fn send_credit_keeps(st: LinkState, st2: LinkState)
    requires
        inv(st),
        send_credit(st, st2),
    ensures
        inv(st2),
{
}

proof fn recv_credit_keeps(st: LinkState, st2: LinkState)
    requires
        inv(st),
        recv_credit(st, st2),
    ensures
        inv(st2),
{
}

proof fn lose_fwd_keeps(st: LinkState, st2: LinkState, i: int)
    requires
        inv(st),
        lose_fwd(st, st2, i),
    ensures
        inv(st2),
{
}

proof fn lose_back_keeps(st: LinkState, st2: LinkState, i: int)
    requires
        inv(st),
        lose_back(st, st2, i),
    ensures
        inv(st2),
{
}

// MILESTONE (optional: change or delete)
proof fn inv_safe(st: LinkState)
    requires
        inv(st),
    ensures
        safety(st),
{
    lemma_send_order(st.fwd, st.abr_g, st.fctbs_g);
}

// MILESTONE (optional: change or delete)
proof fn next_preserves(st: LinkState, st2: LinkState, step: Step)
    requires
        inv(st),
        next_step(st, st2, step),
    ensures
        inv(st2),
{
    // WHY: the match splits the goal into eight cases, which keeps the solver under its rlimit
    // (with this inv even empty arms pass); a lemma per arm names the broken conjunct while inv
    // is being found
    match step {
        Step::SendData(b) => send_data_keeps(st, st2, b),
        Step::SendFc => send_fc_keeps(st, st2),
        Step::Recv => recv_keeps(st, st2),
        Step::Drain(k) => drain_keeps(st, st2, k),
        Step::SendCredit => send_credit_keeps(st, st2),
        Step::RecvCredit => recv_credit_keeps(st, st2),
        Step::LoseFwd(i) => lose_fwd_keeps(st, st2, i),
        Step::LoseBack(i) => lose_back_keeps(st, st2, i),
    }
}

// MILESTONE (optional: change or delete)
proof fn inv_at(bh: Seq<LinkState>, steps: Seq<Step>, k: int)
    requires
        is_behavior(bh, steps),
        0 <= k < bh.len(),
    ensures
        inv(bh[k]),
    decreases k,
{
    if k > 0 {
        inv_at(bh, steps, k - 1);
        next_preserves(bh[k - 1], bh[k], steps[k - 1]);
    }
}

/* SKELETON · behavior_safe
  1. inv_safe (inv ==> safety). safety needs a bound on inflight(fwd), a fact about the whole
     forward link that inv does not state (SKELETON · inv). Prove it in a helper lemma of your
     own over any packet sequence: an induction on drop_first (inflight peels the head) whose
     bound moves in the recursive call. W1 is this construct on a van's route; your requires
     come from inv, and inv_safe calls the helper once.                                 R5, W1
  2. One lemma per step, each `requires inv(st), <action>(st, st2, ..)` and `ensures inv(st2)`
     (eight of them: Drain and the Credit steps too). With the solution's inv each has an empty
     body. Write them before inv is done: each one shows its own step's ✘ lines (R1).
     next_preserves is a match on step whose arms call them. The match is what keeps the solver
     under its resource limit; the lemmas are what name the broken conjunct while inv is
     incomplete.                                                                           R6
  3. inv_at: induction on k (R6): for k > 0, call inv_at at k - 1, then next_preserves on
     steps[k - 1].                                                                         R6
  4. behavior_safe: an assert forall over k whose by block calls inv_at and inv_safe.       W2
  Checkpoints, each a step deleted from the solution. inv_safe's empty body: "postcondition not
  satisfied" on `safety(st)`. The helper's recursive call at the old lower bound, or no call:
  "postcondition not satisfied" on the helper's ensures. next_preserves with an empty body:
  "Resource limit (rlimit) exceeded" on next_preserves (the step lemmas themselves pass). A match
  whose arms are all `{}` verifies with the solution's inv, but with role 4's pairwise fact
  missing it also stops at "Resource limit (rlimit) exceeded", with no ✘ lines, where Recv's own
  lemma names the broken conjunct. inv_at without the call at k - 1: "precondition not
  satisfied" at the next_preserves call, ✘ `inv(tmp%)`. inv_at without the next_preserves call:
  "postcondition not satisfied" on `inv(bh[k])`. behavior_safe's by block without the inv_safe
  call: "assertion failed" on the assert forall; its empty body: "postcondition not satisfied".
*/
// BEGIN SPEC
proof fn behavior_safe(bh: Seq<LinkState>, steps: Seq<Step>)
    requires
        is_behavior(bh, steps),
    ensures
        forall|k: int| 0 <= k < bh.len() ==> safety(#[trigger] bh[k]),
// END SPEC
{
    assert forall|k: int| 0 <= k < bh.len() implies safety(#[trigger] bh[k]) by {
        inv_at(bh, steps, k);
        inv_safe(bh[k]);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Only the Recv of a Data packet grows buf, so inv must make that step safe: the packet's
    blocks must fit under the limit the sender obeyed, and the sender's limit under the
    receiver's (R1). Mirrors (R2) and "the sender is not past its limit" (R3) turn the 12-bit
    test into a true comparison of the ghost counts. The links keep send order, which is a
    pairwise fact (R4). safety itself comes in inv_safe, from an induction whose bound moves
    (R5, W1). next_preserves needs a match on the step (rlimit); its arms call one lemma per
    step (R6, W2).
H2. Helpers: stamp(p), a match returning the fctbs_g of either variant; mirrored(p), true for
    Data and fctbs == fctbs_g % 4096 for Fc. Role 2 and 3 form one chain:
    abr_g <= fctbs_g <= fccl_g <= abr_g + 1024 - buf. On fwd, per packet:
    abr_g + data_blocks(p) <= stamp(p) <= fctbs_g; pairwise: stamp(fwd[i]) + data_blocks(fwd[j])
    <= stamp(fwd[j]). On back, per Credit: fccl == fccl_g % 4096 and
    st.fccl_g <= back[i].fccl_g <= abr_g + 1024 - buf; pairwise: back[i].fccl_g <= back[j].fccl_g.
    Helper lemma, over any s and bounds lo <= hi: requires role 4's fwd facts with lo in place of
    abr_g and hi in place of fctbs_g, ensures lo + inflight(s) <= hi; the recursive call moves lo
    to stamp(s[0]). inv_safe calls it at (st.fwd, st.abr_g, st.fctbs_g).
H3. inv:  &&& st.fctbs == st.fctbs_g % 4096  &&& st.fccl == st.fccl_g % 4096
          &&& st.abr == st.abr_g % 4096
          &&& st.abr_g <= st.fctbs_g  &&& st.fctbs_g <= st.fccl_g
          &&& st.fccl_g <= st.abr_g + 1024 - st.buf
          &&& forall|i: int| 0 <= i < st.fwd.len() ==> mirrored(#[trigger] st.fwd[i])
                  && st.abr_g + data_blocks(st.fwd[i]) <= stamp(st.fwd[i]) <= st.fctbs_g
          &&& forall|i: int, j: int| 0 <= i < j < st.fwd.len()
                  ==> stamp(#[trigger] st.fwd[i]) + data_blocks(#[trigger] st.fwd[j]) <= stamp(st.fwd[j])
          &&& forall|i: int| 0 <= i < st.back.len() ==> (#[trigger] st.back[i]).fccl == st.back[i].fccl_g % 4096
                  && st.fccl_g <= st.back[i].fccl_g <= st.abr_g + 1024 - st.buf
          &&& forall|i: int, j: int| 0 <= i < j < st.back.len()
                  ==> (#[trigger] st.back[i]).fccl_g <= (#[trigger] st.back[j]).fccl_g
    helper: proof fn lemma_send_order(s: Seq<Pkt>, lo: int, hi: int) requires lo <= hi, role 4
      over s with lo and hi, ensures lo + inflight(s) <= hi, decreases s.len(),
      body: if s.len() > 0 { lemma_send_order(s.drop_first(), stamp(s[0]), hi); }
    next_preserves: match step { Step::SendData(b) => send_data_keeps(st, st2, b), … }
    inv_at: if k > 0 { inv_at(bh, steps, k - 1); next_preserves(bh[k - 1], bh[k], steps[k - 1]); }
*/
