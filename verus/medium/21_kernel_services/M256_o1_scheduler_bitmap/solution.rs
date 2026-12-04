// M256 | O(1) scheduler priority bitmap | 15-20 min | u64::trailing_zeros, by (bit_vector) set/clear-bit forall with requires, nested Vec mutation (queues[p].push, remove(0)), &mut self with a well_formed predicate, assert forall … implies, trigger term
// GOAL
//   Linux 2.6's O(1) scheduler (kernel/sched.c) keeps one FIFO queue of runnable tasks per
//   priority and a bitmap with bit p set exactly when queue p is nonempty, so choosing the next
//   task is one find-first-bit, not a scan. Model: 64 priorities, 0 the most urgent; bit(b, i)
//   says bit i of the u64 b is 1, (b >> i) & 1 == 1, bit 0 the least significant. A RunQueue is
//   the word bitmap plus queues, 64 Vecs of task ids (u16) with each queue's front at index 0.
//   well_formed(): there are 64 queues, and for every p < 64 bit p of bitmap is 1 exactly when
//   queue p is nonempty. enqueue(p, t) appends t to queue p and changes no other queue
//   (enqueue_task: list_add_tail, __set_bit). pick_next() returns None exactly when every queue
//   is empty, changing nothing. Otherwise it returns Some((p, t)): p is the most urgent nonempty
//   queue (sched_find_first_bit), t its front task, which is removed, and the other queues are
//   unchanged (dequeue_task: list_del, then __clear_bit only if queue p is now empty). Both keep
//   well_formed(). A named subset of Linux: one 64-bit word instead of 140 priorities over
//   several words, no active/expired arrays, no nr_active count, and pick_next dequeues the task
//   it picks (in Linux the running task stays on its queue and leaves it when it blocks, or when
//   its timeslice ends and it moves to the expired array).
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub open spec fn bit(b: u64, i: u64) -> bool {
    (b >> i) & 1 == 1
}

pub struct RunQueue {
    pub bitmap: u64,
    pub queues: Vec<Vec<u16>>,
}

impl RunQueue {
    pub open spec fn well_formed(&self) -> bool {
        &&& self.queues.len() == 64
        &&& forall|p: u64| p < 64 ==> (#[trigger] bit(self.bitmap, p) <==> self.queues[p as int].len() > 0)
    }
}
// END SPEC

impl RunQueue {
    /* SKELETON · enqueue
      1. Name the old word: let b0 = self.bitmap. A bit-vector assert reads plain variables
         only; Verus rejects a struct field there.                                            W1
      2. Append t to queue p: self.queues[p].push(t). Only queue p changes and there are still
         64 queues, so the clause about the other queues needs no step.                       R1
      3. The new word b is b0 with bit p set: one shifted 1, ORed in (p < 64 makes the shift
         legal).                                                                              R2
      4. One bit_vector assert, a forall over bit positions q < 64: bit q of b is 1 exactly
         when q is p or bit q of b0 is 1. Its `requires` says what b is.                      R2
      5. Store b in self.bitmap. well_formed() follows: at p the bit is set and the queue
         nonempty; at every other q both are unchanged.
      Checkpoints (try each on a copy: `./check -v --scratch <copy>`). Without step 4:
      "postcondition not satisfied" on final(self).well_formed(). Step 4 without its
      `requires`: "bitvector assertion not satisfied", twice (Verus checks a 32-bit and a 64-bit
      usize). Step 4 with self.bitmap in place of b0: "unsupported for bit-vector", and nothing
      is verified.
    */
// BEGIN SPEC
    pub fn enqueue(&mut self, p: usize, t: u16)
        requires
            old(self).well_formed(),
            p < 64,
        ensures
            final(self).well_formed(),
            final(self).queues[p as int]@ == old(self).queues[p as int]@.push(t),
            forall|q: int| 0 <= q < 64 && q != p ==> final(self).queues[q]@ == old(self).queues[q]@,
// END SPEC
    {
        // WHY: by (bit_vector) cannot read self.bitmap; it needs the word as a plain variable.
        let b0 = self.bitmap;
        self.queues[p].push(t);
        let b = b0 | (1u64 << p as u64);
        assert(forall|q: u64| q < 64 ==> (#[trigger] bit(b, q) == (q == p as u64 || bit(b0, q)))) by (bit_vector)
            requires b == b0 | (1u64 << p as u64);
        self.bitmap = b;
    }

    /* SKELETON · pick_next
      1. let b0 = self.bitmap; let p = b0.trailing_zeros() as usize. Its vstd spec: p <= 64,
         p == 64 exactly when b0 == 0, bit p of b0 is 1 when p < 64, and every bit below p is
         0. These are facts about b0's shifts, not yet about any queue.                     (E108)
      2. Every queue below p is empty: an `assert forall|q: int| 0 <= q < p implies …` whose
         body asserts that bit q of b0 is 0. That term is the trigger of well_formed()'s
         forall, which then says queue q is empty.                                            R3
      3. If p == 64, return None. Step 2 at p = 64 is exactly the None clause, and nothing has
         changed yet.                                                                         R3
      4. Queue p is nonempty: assert that bit p of b0 is 1, for the same reason as step 2.    R4
      5. let t = self.queues[p].remove(0). It needs queue p nonempty (step 4); t is the old
         front, and the queue becomes the rest.                                               R5
      6. Clear bit p only if queue p is now empty: a word b that is b0 with bit p cleared, a
         bit_vector forall like enqueue's step 4 (bit q of b is bit q of b0, except bit p,
         which is 0), then self.bitmap = b. While the queue still holds tasks, keep the bit.  R2 W2
      7. Return Some((p, t)).
      Checkpoints. Without step 2: "postcondition not satisfied" on the match clause, at both
      exits. Step 2 with an empty body: "assertion failed" on the assert forall. Without step
      4: "precondition not satisfied" on remove(0), and "postcondition not satisfied" on the
      match clause. Without step 6: "postcondition not satisfied" on final(self).well_formed().
      With step 6 but without its test (always clear): the same.
    */
// BEGIN SPEC
    pub fn pick_next(&mut self) -> (r: Option<(usize, u16)>)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            match r {
                None => {
                    &&& forall|q: int| 0 <= q < 64 ==> old(self).queues[q].len() == 0
                    &&& *final(self) == *old(self)
                },
                Some((p, t)) => {
                    &&& p < 64
                    &&& old(self).queues[p as int].len() > 0
                    &&& forall|q: int| 0 <= q < p ==> old(self).queues[q].len() == 0
                    &&& t == old(self).queues[p as int][0]
                    &&& final(self).queues[p as int]@ == old(self).queues[p as int]@.subrange(1, old(self).queues[p as int].len() as int)
                    &&& forall|q: int| 0 <= q < 64 && q != p ==> final(self).queues[q]@ == old(self).queues[q]@
                },
            },
// END SPEC
    {
        let b0 = self.bitmap;
        let p = b0.trailing_zeros() as usize;
        // WHY: one fact for both exits; at p == 64 it says every queue is empty.
        assert forall|q: int| 0 <= q < p implies self.queues[q].len() == 0 by {
            assert(!bit(b0, q as u64));
        }
        if p == 64 {
            return None;
        }
        assert(bit(b0, p as u64));
        let t = self.queues[p].remove(0);
        // WHY: the trap. Clearing bit p while queue p still has tasks breaks well_formed().
        if self.queues[p].len() == 0 {
            let b = b0 & !(1u64 << p as u64);
            assert(forall|q: u64| q < 64 ==> (#[trigger] bit(b, q) == (q != p as u64 && bit(b0, q)))) by (bit_vector)
                requires b == b0 & !(1u64 << p as u64);
            self.bitmap = b;
        }
        Some((p, t))
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each method changes one queue (R1, R5) and then fixes one bit of the bitmap with a
    bit_vector forall about plain words (R2, W1). pick_next starts from trailing_zeros of the
    bitmap (E108); R4's trigger term and R3's assert forall turn its bit facts into facts
    about the queues.
H2. enqueue: name the old word, push, set bit p, one bit_vector forall, store. pick_next:
    trailing_zeros first, then prove "every queue below p is empty" before the p == 64 test, so
    one fact serves both exits; assert bit p; remove(0); clear bit p only if queue p has become
    empty (W2 clears unconditionally because a bay holds one car; a queue holds many tasks).
H3. enqueue:  assert(forall|q: u64| q < 64 ==> (#[trigger] bit(b, q) == (q == p as u64 || bit(b0, q))))
                  by (bit_vector) requires b == b0 | (1u64 << p as u64);
    pick_next:  assert forall|q: int| 0 <= q < p implies self.queues[q].len() == 0 by {
                    assert(!bit(b0, q as u64));
                }
                assert(forall|q: u64| q < 64 ==> (#[trigger] bit(b, q) == (q != p as u64 && bit(b0, q))))
                    by (bit_vector) requires b == b0 & !(1u64 << p as u64);
*/
