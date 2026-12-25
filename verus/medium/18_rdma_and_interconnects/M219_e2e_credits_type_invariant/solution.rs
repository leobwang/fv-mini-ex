// M219 | End-to-end credits from lossy ACKs | 10-15 min | #[verifier::type_invariant] with a Ghost field, use_type_invariant(&*self) on &mut self, invariant checked after each field assignment, Ghost parameter, closed spec accessors, tracked proof fn, max over stale ACKs
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC transport only; this problem is the requester's
//   end-to-end flow control for SENDs. Each SEND consumes one receive WQE (work queue element) that
//   the responder posted. Credits counts sent, the SENDs transmitted so far, and limit, the
//   largest total the responder has allowed. The ghost posted is the responder's true total of
//   posted receives (a spec-only count). The type invariant inv says sent <= limit <= posted.
//   ACKs advertise an absolute total adv (the AETH credit count reduced to a message limit), and
//   they may be lost, duplicated or reordered, so adv may be stale. Implement on_ack: posted
//   becomes now (the true total when the ACK arrives, adv <= now) and limit becomes the max of
//   the old limit and adv. Implement try_consume: ok exactly when a credit is held (avail > 0,
//   avail = limit - sent), and then sent grows by one. Prove lemma_no_rnr: sent <= posted, so no
//   SEND finds the receive queue empty (no RNR NAK, receiver not ready).
//
// GUIDE
//   Entries R1–R6 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
mod e2e {
    use vstd::prelude::*;

    pub struct Credits {
        sent: u64,
        limit: u64,
        posted: Ghost<nat>,
    }
// END SPEC

    impl Credits {
// BEGIN SPEC
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            self.sent <= self.limit && self.limit <= self.posted@
        }

        pub closed spec fn sent_spec(self) -> nat {
            self.sent as nat
        }

        pub closed spec fn limit_spec(self) -> nat {
            self.limit as nat
        }

        pub closed spec fn posted_spec(self) -> nat {
            self.posted@
        }

        pub open spec fn avail(self) -> int {
            self.limit_spec() - self.sent_spec()
        }
// END SPEC

        /* SKELETON · on_ack
          1. Ask for the invariant of the value you are handed. On a &mut self the call is
             use_type_invariant(&*self).                                                    R2
          2. Two fields change: posted becomes now (an exec line, `self.posted = Ghost(now);`,
             that only the spec sees), and limit becomes the max of the old limit and adv, so a
             stale ACK takes the empty path and leaves limit unchanged. W1 is these two lines on
             a struct without an invariant.                                            R3 R5 W1
          3. Order the two assignments. Right after each one, the whole inv
             sent <= limit <= posted is a goal again (R4). Work out which field has to move
             first, from what the old inv and the `requires` give you. (Rebuilding the whole
             struct in one `*self = Credits { … };` line also verifies; it has one inv goal, for
             the new value, so the order question does not arise.)                         R4
          Checkpoints. Without step 1: "value may fail to meet its declared type invariant after
          assignment" on the first assignment, with ✘ on both conjuncts of inv. The wrong order:
          the same message on the first assignment, now with ✔ on … sent <= … limit and ✘ only on
          … limit <= … posted. Without the posted line: "postcondition not satisfied" on
          final(self).posted_spec() == now, plus the type-invariant message. Trusting the latest
          ACK (`self.limit = adv;` with no test): "postcondition not satisfied" on the limit
          clause, and the type-invariant message on that line, ✘ … sent <= … limit. A note "not
          all errors may have been reported" beside these is harmless.
        */
// BEGIN SPEC
        pub fn on_ack(&mut self, adv: u64, Ghost(now): Ghost<nat>)
            requires
                adv <= now,
                old(self).posted_spec() <= now,
            ensures
                final(self).sent_spec() == old(self).sent_spec(),
                final(self).limit_spec() == if adv > old(self).limit_spec() { adv as nat } else {
                    old(self).limit_spec()
                },
                final(self).posted_spec() == now,
// END SPEC
        {
            proof { use_type_invariant(&*self); }
            // WHY: posted first. The new limit may be adv, known only to be <= now, so posted
            // must already be now when limit is assigned (inv is re-checked after each line).
            self.posted = Ghost(now);
            // WHY: a stale or duplicated ACK (adv <= limit) must not lower the limit below sent.
            if adv > self.limit {
                self.limit = adv;
            }
        }

        /* SKELETON · try_consume
          1. Ask for the invariant of the value you are handed, as in on_ack.                  R2
          2. No credit held (sent >= limit)? Return false there, changing nothing.
          3. Otherwise add one to sent and return true. sent + 1 <= limit follows from the test,
             but the assignment re-checks all of inv, also limit <= posted, which only step 1
             supplies.                                                                     R4
          Checkpoints. Without step 1: "value may fail to meet its declared type invariant after
          assignment" on the sent assignment, ✘ … limit <= … posted. Without step 2 (always
          spend): the same message, ✘ … sent <= … limit, and "possible arithmetic
          underflow/overflow" on self.sent + 1 (the note "not all errors may have been reported"
          is harmless). Always false (the stub): "postcondition not satisfied" on
          ok == (old(self).avail() > 0).
        */
// BEGIN SPEC
        pub fn try_consume(&mut self) -> (ok: bool)
            ensures
                ok == (old(self).avail() > 0),
                final(self).sent_spec() == old(self).sent_spec() + (if ok { 1int } else { 0int }),
                final(self).limit_spec() == old(self).limit_spec(),
                final(self).posted_spec() == old(self).posted_spec(),
// END SPEC
        {
            // WHY: the sent assignment re-checks all of inv, also limit <= posted.
            proof { use_type_invariant(&*self); }
            if self.sent >= self.limit {
                return false;
            }
            self.sent = self.sent + 1;
            true
        }
    }

    /* SKELETON · lemma_no_rnr
      1. A proof fn has no exec code to check; the fact comes from inv alone. c is `tracked` (a
         proof-mode value that stands for a real object, see R6), so use_type_invariant(c)
         works here and makes c.inv() known. Inside `mod e2e` the closed
         accessors unfold to the fields, so sent <= limit <= posted gives the ensures.      R6
      Checkpoints. The empty body (the stub): "postcondition not satisfied" on
      c.sent_spec() <= c.posted_spec().
    */
// BEGIN SPEC
    pub proof fn lemma_no_rnr(tracked c: &Credits)
        ensures
            c.sent_spec() <= c.posted_spec(),
// END SPEC
    {
        use_type_invariant(c);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. All three need the invariant of the Credits they are handed, and Verus gives it only when
    asked (R2 for &mut self, R6 in a proof fn). on_ack is W1 (a ghost total and a max) on a
    struct whose invariant is re-checked after every field assignment (R4).
H2. on_ack: use_type_invariant(&*self) first. Then set posted before limit: the new limit may be
    adv, which is only known to be <= now, so posted must already be now. Raise limit only when
    adv > limit (R5). try_consume: use_type_invariant(&*self), return false if sent >= limit,
    else add one (E134's shape). lemma_no_rnr: one use_type_invariant line (R6).
H3. on_ack starts with
                 proof { use_type_invariant(&*self); }
                 self.posted = Ghost(now);
    After the second line inv asks for limit <= now. The old inv gives limit <= posted, and the
    `requires` gives the old posted <= now. In the other order, inv would ask for adv <= the old
    posted, which nothing gives. In try_consume, which test makes sent + 1 <= limit true?
*/
