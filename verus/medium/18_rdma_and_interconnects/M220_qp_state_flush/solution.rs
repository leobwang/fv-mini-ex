// M220 | QP states and flush on error | 10-15 min | match on a pair of enums, Copy enum field of &mut self, bool result specified with ==, whole-struct frame *final(self) == *old(self), struct well-formedness, matches!, Seq::map_values with a struct closure, Vec built by push to an exact Seq equality
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC (reliable connected) transport only; this problem is
//   the state machine of one queue pair (QP: the send and receive queues of one connection) and
//   its send queue. States: RESET, INIT, RTR (ready to receive), RTS (ready to send) and ERR
//   only (no SQD or SQE, the send-queue-drained and send-queue-error states; no attribute-only
//   moves such as RTS->RTS).
//   outstanding lists the wr_id (the caller's 64-bit tag) of every work request (WR) posted to the
//   send queue and not yet completed, in post order. wf (frozen): only a QP in RTS has
//   outstanding WRs. Each method requires wf and keeps it.
//   - modify(to) makes the moves of the frozen table allowed: RESET->INIT, INIT->RTR, RTR->RTS,
//     and any state -> RESET. It returns ok == allowed(state, to). A move to RESET drops the
//     outstanding WRs with no completions; a refused move changes nothing.
//   - post_send(wr_id) appends wr_id exactly when the QP is in RTS. The model refuses a post in
//     any other state (real IB accepts a post in ERR and flushes it at once).
//   - to_error is the move to ERR, legal from any state (modify refuses to == Err). The QP
//     flushes: it returns one completion queue entry (CQE) per outstanding WR, in post order,
//     each with status WrFlushErr (IBV_WC_WR_FLUSH_ERR), and keeps none outstanding.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The three methods below each have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
#[derive(Clone, Copy)]
enum QpState {
    Reset,
    Init,
    Rtr,
    Rts,
    Err,
}

enum WcStatus {
    Success,
    WrFlushErr,
}

struct Cqe {
    wr_id: u64,
    status: WcStatus,
}

struct Qp {
    state: QpState,
    outstanding: Vec<u64>,
}

spec fn allowed(from: QpState, to: QpState) -> bool {
    match (from, to) {
        (_, QpState::Reset) => true,
        (QpState::Reset, QpState::Init) => true,
        (QpState::Init, QpState::Rtr) => true,
        (QpState::Rtr, QpState::Rts) => true,
        _ => false,
    }
}

spec fn flushed(ids: Seq<u64>) -> Seq<Cqe> {
    ids.map_values(|id: u64| Cqe { wr_id: id, status: WcStatus::WrFlushErr })
}
// END SPEC

impl Qp {
// BEGIN SPEC
    spec fn wf(&self) -> bool {
        self.outstanding.len() > 0 ==> self.state is Rts
    }
// END SPEC

    /* SKELETON · modify
      1. Decide before you change anything: ok = a match on the pair (self.state, to), one arm
         per move of allowed, in allowed's order, with `_ => false` last. QpState is Copy, so
         the pair copies self.state out of &mut self.                                        R1
      2. Refused: return false at once. The struct is then *old(self), field for field.       R2
      3. Accepted: a move to RESET also empties outstanding. Exec code cannot write `to is
         Reset`; test it with matches! (or if let). Then assign the new state and return true.
         Given wf, every accepted move ends with outstanding empty (a move not to RESET starts
         in RESET, INIT or RTR, which hold none), so emptying it on every accepted move also
         verifies; the matches! test states the RESET rule the way the spec writes it.        R3
      4. final(self).wf() needs no code: it follows from old(self).wf() (which QPs can have
         outstanding WRs, and which moves leave RTS without going to RESET?).               R4 W1
      Checkpoints. An arm missing, say (Rtr, Rts): "postcondition not satisfied" on
      ok == allowed(old(self).state, to). The state assigned before the early return: the same
      error on final(self).wf() and on !ok ==> *final(self) == *old(self). Without step 2:
      the same error on final(self).wf() and on ok == allowed(..). With no emptying at all:
      the same error on final(self).wf() and on the ok ==> final(self).outstanding@ clause.
      `to is Reset` in exec code: "cannot test variant in exec mode" (before verification).
    */
// BEGIN SPEC
    fn modify(&mut self, to: QpState) -> (ok: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            ok == allowed(old(self).state, to),
            ok ==> final(self).state == to,
            ok ==> final(self).outstanding@ == if to is Reset {
                Seq::<u64>::empty()
            } else {
                old(self).outstanding@
            },
            !ok ==> *final(self) == *old(self),
// END SPEC
    {
        // WHY: decide before any assignment; a refused move must leave *self exactly as it was.
        let ok = match (self.state, to) {
            (_, QpState::Reset) => true,
            (QpState::Reset, QpState::Init) => true,
            (QpState::Init, QpState::Rtr) => true,
            (QpState::Rtr, QpState::Rts) => true,
            _ => false,
        };
        if !ok {
            return false;
        }
        // WHY: exec code cannot test a variant with `is`; matches! can.
        if matches!(to, QpState::Reset) {
            self.outstanding = Vec::new();
        }
        self.state = to;
        true
    }

    /* SKELETON · post_send
      1. Not in RTS: return false and change nothing (matches! on self.state).                R3
      2. In RTS: push wr_id onto self.outstanding and return true. wf holds because the
         state is RTS.                                                                    R4 W1
      Checkpoints. Pushing in every state: "postcondition not satisfied" on final(self).wf()
      and on ok == (old(self).state is Rts).
    */
// BEGIN SPEC
    fn post_send(&mut self, wr_id: u64) -> (ok: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            ok == (old(self).state is Rts),
            final(self).state == old(self).state,
            final(self).outstanding@ == if ok {
                old(self).outstanding@.push(wr_id)
            } else {
                old(self).outstanding@
            },
// END SPEC
    {
        if !matches!(self.state, QpState::Rts) {
            return false;
        }
        self.outstanding.push(wr_id);
        true
    }

    /* SKELETON · to_error
      1. Build the completions first, while outstanding still holds the WRs: r starts empty,
         and a loop over 0..self.outstanding.len() pushes the flush CQE of entry i.           R6
      2. Invariant: what r holds after i passes, stated through the first i entries of
         outstanding. Adapt it from W2, which has this shape on other objects (R6 says why it
         holds); a pointwise form (r's length plus one clause per entry) also works. The loop
         assigns nothing in self, so it needs no invariant about self.                      R5 R7
      3. After the loop: empty outstanding, set the state to Err, and return r.               R3 W2
      Checkpoints. Without the invariant: "postcondition not satisfied" on
      cqes@ == flushed(old(self).outstanding@), tree cqes.view() =~= flushed(…) ✘. Without
      emptying outstanding: the same error on final(self).wf() and on
      final(self).outstanding.len() == 0. A pointwise invariant without r.len() == i:
      "invariant not satisfied at end of loop body" on it, plus the postcondition error (a
      "recommendation not met" note beside them is harmless). A struct literal right after
      == without parentheses: "struct literals are not allowed here" (before verification).
    */
// BEGIN SPEC
    fn to_error(&mut self) -> (cqes: Vec<Cqe>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).state is Err,
            final(self).outstanding.len() == 0,
            cqes@ == flushed(old(self).outstanding@),
// END SPEC
    {
        let mut r: Vec<Cqe> = Vec::new();
        for i in 0..self.outstanding.len()
            invariant
                // WHY: the loop assigns nothing in self, so self.outstanding needs no invariant.
                r@ == flushed(self.outstanding@.subrange(0, i as int)),
        {
            r.push(Cqe { wr_id: self.outstanding[i], status: WcStatus::WrFlushErr });
        }
        self.outstanding = Vec::new();
        self.state = QpState::Err;
        r
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. modify is R1's match plus R2's early return plus R3's assignments. post_send is W1 with RTS
    in place of Bright. to_error is W2: a loop that builds the CQEs, then two assignments.
H2. modify: copy allowed's four arms into an exec match on (self.state, to); if !ok return false;
    if matches!(to, QpState::Reset) reset outstanding to Vec::new(); assign the state. to_error:
    the invariant says r is the flush of the first i outstanding WRs (R6's prefix form), or,
    pointwise, r.len() == i and each r[k] is the CQE for outstanding[k] (a struct literal after
    == needs parentheses, R5).
H3. let ok = match (self.state, to) {
        (_, QpState::Reset) => true,
        (QpState::Reset, QpState::Init) => true,
        (QpState::Init, QpState::Rtr) => true,
        (QpState::Rtr, QpState::Rts) => true,
        _ => false,
    };
    to_error's loop:  invariant r@ == flushed(self.outstanding@.subrange(0, i as int)),
*/
