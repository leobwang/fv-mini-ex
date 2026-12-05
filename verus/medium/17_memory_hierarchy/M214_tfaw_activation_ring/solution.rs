// M214 | tRRD and tFAW with a ring of four | 15-20 min | Ghost<Seq> history field, ring buffer indexed (head + k) % 4, trigger-shaped instances, a counterexample through a two-entry trigger, assert forall with an index shift, &mut self
// GOAL
//   A DRAM rank opens a row of one of its banks with an ACT (activate) command. Named JEDEC
//   subset: one rank, ACT commands only, times in integer clock cycles, no bank groups (no
//   tRRD_L/tRRD_S split), no tRC (the spacing of two ACTs to the same bank), and two timing
//   rules: tRRD = 4 (consecutive ACTs at least 4 cycles apart) and tFAW = 20 (the four-activate window:
//   an ACT at least 20 cycles after the ACT four before it, so no 20-cycle window holds more
//   than four ACTs). As on real parts, tFAW is more than 4 * tRRD = 16, so it is a check of its
//   own: ACTs at cycles 0, 4, 8, 12, 16 meet tRRD, but the fifth breaks tFAW (16 - 0 < 20).
//   legal(acts), frozen, says the times never decrease and both rules hold. Each conjunct is a
//   forall over a pair of indices (i, j) whose trigger is both entries, acts[i] and acts[j]: the
//   verifier uses an instance only when both entries are mentioned. The first conjunct follows
//   from tRRD; it is stated so that no proof has to chain tRRD steps.
//   ActRing is the controller's record of the ACTs it issued. The ghost field log (proof-only)
//   holds every ACT time, oldest first. ring has 4 slots and holds the last count entries of log,
//   where count = min(4, log.len()): the oldest of them in slot head, the next in slot
//   (head + 1) % 4, and so on, wrapping around. well_formed, frozen, says exactly this, plus
//   legal(log).
//   1. newest(): the last ACT time, log.last(), read from the ring.
//   2. oldest(): with at least 4 ACTs, the ACT four back, log[log.len() - 4], read from the ring.
//   3. try_act(now): return whether an ACT at cycle now keeps the log legal; if so, record it in
//      the ring and the log, and otherwise leave the log unchanged. now is at least the last ACT
//      time and below 2^62.
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub open spec fn legal(acts: Seq<u64>) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < acts.len() ==> #[trigger] acts[i] <= #[trigger] acts[j]
    &&& forall|i: int, j: int| 0 <= i && j == i + 1 && j < acts.len() ==>
            #[trigger] acts[i] + 4 <= #[trigger] acts[j]
    &&& forall|i: int, j: int| 0 <= i && j == i + 4 && j < acts.len() ==>
            #[trigger] acts[i] + 20 <= #[trigger] acts[j]
}

pub struct ActRing {
    pub ring: Vec<u64>,
    pub head: usize,
    pub count: usize,
    pub log: Ghost<Seq<u64>>,
}

impl ActRing {
    pub open spec fn well_formed(&self) -> bool {
        &&& self.ring.len() == 4
        &&& self.head < 4
        &&& self.count == if self.log@.len() < 4 { self.log@.len() } else { 4 }
        &&& legal(self.log@)
        &&& forall|k: int| 0 <= k < self.count ==>
                #[trigger] self.ring[(self.head + k) % 4] == self.log@[self.log@.len() - self.count + k]
    }
}
// END SPEC

impl ActRing {
    /* SKELETON · newest
      Given (frozen, nothing to write): legal, ActRing and well_formed. The last clause of
      well_formed (the ring clause) is a forall over k with trigger self.ring[(self.head + k) % 4].
      1. count > 0 needs nothing: well_formed makes count == log.len() below 4 ACTs, else 4.
      2. The newest ACT is entry k = count - 1 of the ring clause: slot (head + count - 1) % 4,
         log index log.len() - count + (count - 1) == log.len() - 1. The forall fires only on an
         index of the trigger's shape, head plus something, then % 4, and (head + count) - 1 is
         not that shape. So assert the instance first, with the slot written
         (self.head + (self.count - 1)) % 4 and the log index written log.len() - 1.         R1
      3. Return self.ring[(self.head + self.count - 1) % 4]. The % 4 keeps the index below
         ring.len() == 4, and head < 4, 0 < count <= 4 rule out overflow and underflow.       R2
      Checkpoints. Without the step-2 assert: "postcondition not satisfied" on
      t == self.log@.last(). Try it on a copy: tools/check-file <copy>.rs.
    */
    // BEGIN SPEC
    fn newest(&self) -> (t: u64)
        requires
            self.well_formed(),
            self.log@.len() > 0,
        ensures
            t == self.log@.last(),
    // END SPEC
    {
        // WHY: the index (head + count) - 1 does not have the trigger's shape head + k.
        assert(self.ring[(self.head + (self.count - 1)) % 4] == self.log@[self.log@.len() - 1]);
        self.ring[(self.head + self.count - 1) % 4]
    }

    /* SKELETON · oldest
      1. log.len() >= 4 makes count == 4, so the ACT four back is entry k = 0 of the ring
         clause: slot (head + 0) % 4 == head, log index log.len() - 4 + 0.
      2. The read self.ring[self.head] has no + at all, so it does not fire the ring clause:
         assert the instance first, with the slot written (self.head + 0) % 4.                R1
      3. Return self.ring[self.head]. That (head + 0) % 4 is head needs nothing.               R2
      Checkpoints. Without the step-2 assert: "postcondition not satisfied" on
      t == self.log@[self.log@.len() - 4].
    */
    // BEGIN SPEC
    fn oldest(&self) -> (t: u64)
        requires
            self.well_formed(),
            self.log@.len() >= 4,
        ensures
            t == self.log@[self.log@.len() - 4],
    // END SPEC
    {
        assert(self.ring[(self.head + 0) % 4] == self.log@[self.log@.len() - 4]);
        self.ring[self.head]
    }

    /* SKELETON · try_act
      The conjuncts of legal, in order: the order clause, the tRRD clause, the tFAW clause.
      1. Snapshots before anything changes, so the asserts below stay short:
           let ghost s = self.log@;  let ghost r = self.ring@;  let ghost h = self.head as int;
      2. tRRD. If count > 0: let last = self.newest(). If now - last < 4 (no underflow: the
         requires puts now at or above log.last()), refuse. The ensures then needs
         !legal(s.push(now)): an instance of the tRRD clause that is false. The verifier does
         not search for one, and it builds an instance only from both trigger entries. So
         assert the broken instance, both entries written on s.push(now): entry s.len() - 1,
         plus 4, is above entry s.len(). Then return false; nothing has changed.                R3
      3. tFAW. If count == 4 (then s.len() >= 4): let first = self.oldest(). If
         now - first < 20 (no underflow: the order clause puts first at or below log.last()),
         refuse the same way, with the pair (s.len() - 4, s.len()) and 20. Below 4 ACTs the
         tFAW clause has no instance that ends at the new entry.                                R3, W2
      4. Record, in two cases:                                                                R2
           count < 4:  set slot (head + count) % 4 to now, then count = count + 1;
           count == 4: set slot head (the oldest) to now, then head = (head + 1) % 4.
      5. Append to the ghost log, in proof { }: self.log = Ghost(s.push(now)).                 R4
      6. legal(s.push(now)) needs nothing: steps 2 and 3 passed for the pairs that end at the
         new entry, and legal(s) covers the old pairs. The ring clause for the new state needs
         an assert forall over 0 <= k < self.count whose body is the ring clause's body (copy
         it with its #[trigger]).                                                              R5, W1
           count was below 4: nothing inside. Old entries kept their slots, and the new entry
           is k = old count, the slot just written.
           count was 4 (s.len() >= 4) and k < 3: new entry k is old entry k + 1. Assert the old
           ring clause at k + 1, written with r, h and s: r at slot (h + (k + 1)) % 4 equals s
           at s.len() - 4 + (k + 1).
           k == 3: the value just written, nothing inside.
      7. Return true.
      Checkpoints. Without the step-2 assert: "postcondition not satisfied" on
      ok == legal(old(self).log@.push(now)), pointing at the tRRD clause (the tree also marks the
      tFAW clause ✘: neither is decided there). Without the step-3 assert: the same error,
      pointing at the tFAW clause. Without all of step 3 (no tFAW check): "postcondition not
      satisfied" on final(self).well_formed() and on ok == legal(old(self).log@.push(now)),
      ✘ the tFAW clause. Without the k + 1 assert in step 6: "assertion failed" on the assert
      forall. Without the whole assert forall: "postcondition not satisfied" on
      final(self).well_formed(), ✘ the ring clause. Without step 5: "assertion failed" on the
      assert forall and "postcondition not satisfied" on final(self).well_formed(); Verus stops
      there, before it reaches the ensures ok ==> final(self).log@ == old(self).log@.push(now).
    */
    // BEGIN SPEC
    fn try_act(&mut self, now: u64) -> (ok: bool)
        requires
            old(self).well_formed(),
            now < 0x4000_0000_0000_0000,
            old(self).log@.len() > 0 ==> old(self).log@.last() <= now,
        ensures
            final(self).well_formed(),
            ok == legal(old(self).log@.push(now)),
            ok ==> final(self).log@ == old(self).log@.push(now),
            !ok ==> final(self).log@ == old(self).log@,
    // END SPEC
    {
        let ghost s = self.log@;
        let ghost r = self.ring@;
        let ghost h = self.head as int;
        if self.count > 0 {
            let last = self.newest();
            if now - last < 4 {
                // WHY: a false legal needs a broken instance, and the trigger needs both entries.
                assert(s.push(now)[s.len() - 1] + 4 > s.push(now)[s.len() as int]);
                return false;
            }
        }
        if self.count == 4 {
            let first = self.oldest();
            if now - first < 20 {
                assert(s.push(now)[s.len() - 4] + 20 > s.push(now)[s.len() as int]);
                return false;
            }
        }
        if self.count < 4 {
            self.ring.set((self.head + self.count) % 4, now);
            self.count = self.count + 1;
        } else {
            self.ring.set(self.head, now);
            self.head = (self.head + 1) % 4;
        }
        proof {
            self.log = Ghost(s.push(now));
        }
        assert forall|k: int| 0 <= k < self.count implies
            #[trigger] self.ring[(self.head + k) % 4] == self.log@[self.log@.len() - self.count + k] by {
            if s.len() >= 4 && k < 3 {
                // WHY: after head moves on, new entry k is old entry k + 1, a term no line mentions.
                assert(r[(h + (k + 1)) % 4] == s[s.len() - 4 + (k + 1)]);
            }
        }
        true
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each read is one instance of well_formed's ring clause at a chosen k: k = count - 1 for
    newest, k = 0 for oldest, written in the trigger's shape (R1). try_act refuses with the
    broken instance of legal, both entries named (R3), and accepts with a ghost push (R4) and an
    assert forall (R5, W1).
H2. newest and oldest: one assert each, whose left side is self.ring[(self.head + K) % 4] with
    K the entry. try_act: a refusal compares s.push(now)[s.len() - 1] (tRRD) or
    s.push(now)[s.len() - 4] (tFAW) with s.push(now)[s.len() as int]. On acceptance, the
    assert forall over k < self.count needs one assert inside, only when the ring was full and
    k < 3: the old ring clause (on the snapshots r, h, s) at k + 1.
H3. newest: assert(self.ring[(self.head + (self.count - 1)) % 4] == self.log@[self.log@.len() - 1]);
    oldest: assert(self.ring[(self.head + 0) % 4] == self.log@[self.log@.len() - 4]);
    try_act, refusing on tRRD (now - last < 4):
      assert(s.push(now)[s.len() - 1] + 4 > s.push(now)[s.len() as int]);
    try_act, refusing on tFAW (now - first < 20):
      assert(s.push(now)[s.len() - 4] + 20 > s.push(now)[s.len() as int]);
    try_act, accepting, after proof { self.log = Ghost(s.push(now)); }:
      assert forall|k: int| 0 <= k < self.count implies
          #[trigger] self.ring[(self.head + k) % 4] == self.log@[self.log@.len() - self.count + k] by {
          if s.len() >= 4 && k < 3 {
              assert(r[(h + (k + 1)) % 4] == s[s.len() - 4 + (k + 1)]);
          }
      }
*/
