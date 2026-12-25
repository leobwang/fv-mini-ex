// M221 | Selective signaling: a full send queue holds a signaled request | 10-15 min | Ghost Set field in a struct, strengthening a non-inductive invariant, exists witness, Option result with is and matches, &mut self with old/final
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC transport only (reliable connected: each queue pair, a
//   send queue plus a receive queue, talks to one remote queue pair, with hardware ACKs); this
//   problem is one send queue (SQ) of depth 8 under selective signaling (sq_sig_all = 0 in ibverbs,
//   the Linux userspace verbs library: only requests posted signaled give a completion). The host
//   posts work queue elements (WQEs) into a ring of 8 slots. pi counts the WQEs posted and ci the
//   slots the host has freed; the ghost done counts the WQEs the NIC has executed (all from 0, WQE
//   k sits in slot k % 8). A WQE is posted signaled (IBV_SEND_SIGNALED) or not, and only a signaled
//   WQE j gives a completion (CQE): when the host takes it, every slot up to j is free
//   (ci = j + 1). The ghost set sig holds the signaled indices; run counts the unsignaled WQEs
//   posted since the last signaled one. The frozen safe() says ci <= done <= pi <= ci + 8 and that
//   a full SQ (pi == ci + 8) holds a signaled WQE, whose CQE can free it. Nothing says that the NIC
//   ever executes that WQE: after 8 posts and no other step the SQ is full and stays full.
//   safe() is not inductive. Write inv() so that wf() == safe() && inv() holds for new() and
//   survives each step, and write the steps: post signals if asked or if run == 7 (forced) and
//   returns None exactly when the SQ is full; nic_exec executes one WQE; on_cqe takes the CQE of
//   the signaled WQE j.
//
// GUIDE
//   Entries R1–R4 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct Sq {
    pi: u64,
    ci: u64,
    run: u64,
    sig: Ghost<Set<nat>>,
    done: Ghost<nat>,
}
// END SPEC

impl Sq {
// BEGIN SPEC
    spec fn safe(&self) -> bool {
        &&& self.ci <= self.done@ <= self.pi <= self.ci + 8
        &&& self.pi == self.ci + 8 ==> exists|j: nat| self.sig@.contains(j) && self.ci <= j < self.pi
    }

    spec fn wf(&self) -> bool {
        self.safe() && self.inv()
    }
// END SPEC

    /* SKELETON · inv
      1. Start from why safe() is not inductive: post fills the SQ, and nothing you know says
         that one of the 8 WQEs in it is signaled. Find the fact the host's counter run gives
         you, written as conjuncts, one per line, with &&& in front.                          R3
      2. A bound on run. post adds 1 to it, so without a bound run + 1 may overflow; the
         forced signal at run == 7 keeps it small.                                            R3
      3. Where the most recent signaled WQE is, as an index computed from pi and run, stated
         only once there is one (before the first signaled post there is none).            R3 W1
      4. Check it against new(): pi = run = 0, sig empty. new() is frozen, so inv must hold
         there, and nic_exec and on_cqe must keep it too (they leave pi, run and sig alone).
      Checkpoints (post written). inv left as `true`: "possible arithmetic underflow/overflow" on
      self.run + 1 in post, "assertion failed" on post's witness assert, and "postcondition not
      satisfied" on final(self).wf() in nic_exec. Without the step 2 bound: the overflow, and
      "postcondition not satisfied" on final(self).wf() in post and in nic_exec. Without the
      step 3 conjunct: "assertion failed" on the witness, and the nic_exec postcondition. A
      note "not all errors may have been reported" beside these is harmless.
    */
// BEGIN SPEC
    spec fn inv(&self) -> bool
// END SPEC
    {
        &&& self.run <= 7
        // WHY: the forced signal at run == 7 means the last signaled WQE is at most 8 back; this
        // names it, so a full SQ (ci == pi - 8 <= pi - run - 1) contains it.
        &&& self.pi > self.run ==> self.sig@.contains((self.pi - self.run - 1) as nat)
    }

// BEGIN SPEC
    fn new() -> (q: Sq)
        ensures
            q.wf(),
            q.pi == 0 && q.ci == 0 && q.run == 0 && q.done@ == 0 && q.sig@ == Set::<nat>::empty(),
    {
        Sq { pi: 0, ci: 0, run: 0, sig: Ghost(Set::empty()), done: Ghost(0) }
    }
// END SPEC

    /* SKELETON · post
      1. Full SQ? Test it as self.pi - self.ci == 8 (wf gives ci <= pi, so no underflow) and
         return None there, changing nothing.                                                 R4
      2. Decide s = want || self.run == 7 (the forced signal).
      3. If s: add pi to sig with a Ghost assignment, and set run to 0. Else run + 1.         R1
      4. pi + 1 (the requires bound pi < 2^63 keeps it in range).
      5. The witness. If the SQ is now full, safe() asks for a signaled j with ci <= j < pi,
         and the verifier does not search for one: name it with an assert of the step 3 inv
         fact at the new state. That fact holds only once a signaled WQE exists, so assert the
         implication, guard ==> sig@.contains(…), not the bare contains.                   R2 W1
      6. Return Some(s).                                                                      R4
      Checkpoints. Without step 5: "postcondition not satisfied" on final(self).wf(). Step 5 as
      a bare assert(self.sig@.contains(…)): "assertion failed" on it (it fails while pi == run).
    */
// BEGIN SPEC
    fn post(&mut self, want: bool) -> (r: Option<bool>)
        requires
            old(self).wf(),
            old(self).pi < 0x8000_0000_0000_0000,
        ensures
            final(self).wf(),
            r is None <==> old(self).pi == old(self).ci + 8,
            r is None ==> *final(self) == *old(self),
            r matches Some(s) ==> {
                &&& s == (want || old(self).run == 7)
                &&& final(self).pi == old(self).pi + 1
                &&& final(self).ci == old(self).ci
                &&& final(self).done@ == old(self).done@
                &&& final(self).run == if s { 0 } else { old(self).run + 1 }
                &&& final(self).sig@ == if s { old(self).sig@.insert(old(self).pi as nat) }
                    else { old(self).sig@ }
                &&& old(self).pi >= 8 ==> old(self).pi - 8 < old(self).done@
            },
// END SPEC
    {
        if self.pi - self.ci == 8 {
            return None;
        }
        let s = want || self.run == 7;
        if s {
            self.sig = Ghost(self.sig@.insert(self.pi as nat));
            self.run = 0;
        } else {
            self.run = self.run + 1;
        }
        self.pi = self.pi + 1;
        // WHY: the witness for safe()'s exists; guarded, since before the first signaled post
        // (pi == run) there is no signaled WQE to name.
        assert(self.pi > self.run ==> self.sig@.contains((self.pi - self.run - 1) as nat));
        Some(s)
    }

    /* SKELETON · nic_exec
      1. The NIC executes WQE done: one Ghost assignment, done@ + 1. Nothing else changes.    R1
      Checkpoints. With your inv this needs no assert. With inv too weak (no step 3 conjunct):
      "postcondition not satisfied" on final(self).wf(), because the full-SQ witness that safe()
      asks for is no longer named by any fact.
    */
// BEGIN SPEC
    fn nic_exec(&mut self)
        requires
            old(self).wf(),
            old(self).done@ < old(self).pi,
        ensures
            final(self).wf(),
            final(self).done@ == old(self).done@ + 1,
            final(self).pi == old(self).pi && final(self).ci == old(self).ci,
            final(self).run == old(self).run && final(self).sig@ == old(self).sig@,
// END SPEC
    {
        self.done = Ghost(self.done@ + 1);
    }

    /* SKELETON · on_cqe
      1. The host takes the CQE of WQE j: every slot up to j is free, so ci becomes j + 1.
         j < done <= pi keeps j + 1 in range. After this the SQ is not full (j >= old ci), so
         safe() needs no witness here.
      Checkpoints. The empty body: "postcondition not satisfied" on final(self).ci == j + 1.
    */
// BEGIN SPEC
    fn on_cqe(&mut self, j: u64)
        requires
            old(self).wf(),
            old(self).sig@.contains(j as nat),
            old(self).ci <= j < old(self).done@,
        ensures
            final(self).wf(),
            final(self).ci == j + 1,
            final(self).pi == old(self).pi && final(self).done@ == old(self).done@,
            final(self).run == old(self).run && final(self).sig@ == old(self).sig@,
// END SPEC
    {
        self.ci = j + 1;
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. safe() alone does not survive post (R3): nothing says the full SQ holds a signaled WQE. The
    counter run does: with the forced signal, the last signaled WQE is never more than 8 slots
    back. Put that in inv, then name it in post as the witness for the exists (R2), as in W1.
H2. inv has two conjuncts: run <= 7, and "the WQE just before the run of unsignaled ones is
    signaled", guarded by "there is such a WQE" (pi > run). In post, add pi to sig with
    self.sig = Ghost(…) (R1); return None first when full (R4). nic_exec is one Ghost
    assignment; on_cqe one exec assignment.
H3. inv:  &&& self.run <= 7
          &&& self.pi > self.run ==> self.sig@.contains((self.pi - self.run - 1) as nat)
    post, last line before Some(s):
          assert(self.pi > self.run ==> self.sig@.contains((self.pi - self.run - 1) as nat));
*/
