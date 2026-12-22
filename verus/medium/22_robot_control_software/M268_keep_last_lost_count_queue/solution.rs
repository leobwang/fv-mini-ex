// M268 | ROS 2 KEEP_LAST(depth) queue with a lost-message count | 15-20 min | struct with Ghost fields, ring indices without %, Seq::new view, =~= with a subrange of a ghost history, counter tied to ghost indices, &mut self
// GOAL
//   In ROS 2 (Robot Operating System 2: robot programs exchange messages), a subscription with
//   history policy KEEP_LAST(depth) holds at most depth unread messages. When a message arrives and
//   the queue is full, the OLDEST unread message is overwritten. The queue here follows the class
//   RingBufferImplementation of rclcpp, the C++ client library of ROS 2, which uses it for messages
//   sent inside one process. Subset modeled: one publisher, one subscription, called one at a time
//   (no lock); a message is a u64; no reliability, durability or deadlines. Added here: rclcpp's
//   buffer overwrites silently, while this one counts each overwritten message, like total_count in
//   ROS 2's MESSAGE_LOST event.
//   buf is a ring of depth slots. The len queued messages start at slot head, oldest first, and
//   continue at slot 0 after the last slot. Three ghost fields, which exist only for the proof, keep
//   the books: hist is every message ever published, in order; next is the index in hist of the
//   oldest message still queued (hist.len() when none is); taken is how many take has delivered.
//   The invariant wf is given: the queue is exactly hist from index next to its end, and
//   lost == next - taken. So delivered + lost + queued == published: no message disappears uncounted.
//   Write publish(m) (append m, overwriting and counting the oldest message when full) and take()
//   (None when the queue is empty; otherwise the oldest message, with the lost count so far).
//   Example, depth 2: publish 5, 6, 7. Message 5 is overwritten, the queue is [6, 7], lost is 1, and
//   take returns Some((6, 1)). A second take returns Some((7, 1)), a third None.
//
// GUIDE
//   Entries R1–R6, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two methods below each have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// Given, nothing to write in this block: the queue, its invariant, and the empty queue.
// BEGIN SPEC
struct KeepLast {
    buf: Vec<u64>,           // the ring; its length is the depth
    head: usize,             // slot of the oldest queued message
    len: usize,              // number of queued messages
    lost: u64,               // messages overwritten before they were taken
    hist: Ghost<Seq<u64>>,   // every message published so far, in order
    next: Ghost<int>,        // index in hist of the oldest queued message
    taken: Ghost<int>,       // number of messages delivered by take
}

spec fn max(a: int, b: int) -> int {
    if a >= b { a } else { b }
}

impl KeepLast {
    spec fn depth(&self) -> int {
        self.buf.len() as int
    }

    // The slot of the i-th queued message (0 = oldest), going round the ring.
    spec fn slot(&self, i: int) -> int {
        if self.head + i < self.depth() { self.head + i } else { self.head + i - self.depth() }
    }

    // The queued messages, oldest first.
    spec fn queued(&self) -> Seq<u64> {
        Seq::new(self.len as nat, |i: int| self.buf[self.slot(i)])
    }

    spec fn wf(&self) -> bool {
        &&& 1 <= self.depth() <= 1024
        &&& self.head < self.depth()
        &&& self.hist@.len() < 0x4000_0000_0000_0000  // 2^62
        &&& self.hist@.len() - self.depth() <= self.next@ <= self.hist@.len()
        &&& self.queued() == self.hist@.subrange(self.next@, self.hist@.len() as int)
        &&& 0 <= self.taken@ <= self.next@
        &&& self.lost == self.next@ - self.taken@
    }

    fn new(depth: usize) -> (q: KeepLast)
        requires
            1 <= depth <= 1024,
        ensures
            q.wf(),
            q.depth() == depth,
            q.hist@ == Seq::<u64>::empty(),
    {
        let q = KeepLast {
            buf: vec![0u64; depth],
            head: 0,
            len: 0,
            lost: 0,
            hist: Ghost(Seq::empty()),
            next: Ghost(0),
            taken: Ghost(0),
        };
        assert(q.queued() =~= q.hist@.subrange(0, 0));
        q
    }
// END SPEC

    /* SKELETON · publish
      1. Before changing anything, name the old queue in ghost code (R4). If you write step 5's
         fact for the full branch per index, also make the old queue's length known to be len.  R3
      2. Branch on whether there is a free slot. No loop, and no `%`.
      3. Free slot: compute the slot after the newest message, going round the ring (R2), write m
         there, and count it. Which ghost fields change?                                       R1
      4. Full: the oldest message is the one to give up. Write m over it and move head. A message
         is gone without being delivered: keep the last clause of wf true.                 R1, R2
      5. In each branch, after all updates, prove wf's queue clause in two moves. First say how
         the new queue follows from the old one: free slot, one whole-sequence fact; full, either
         a whole-sequence fact again, or one fact per index (then look at which indices it holds
         for). Then compare the new queue with the right part of the new history. The other clauses
         of wf need no step.                                                               R4, R5
      Checkpoints (measured with a solution that does its steps in this order).
      - Full branch written per index, without the old queue's length: "assertion failed" on both
        of its step 5 asserts. The free-slot branch and the whole-sequence form do not need it.
      - Moving head without going round the ring: "postcondition not satisfied" on
        `final(self).wf()`, with ✘ on `head < depth()`.
      - Without the first move of step 5, in either branch: "assertion failed" on that branch's
        second move.
      - Without the second move, in either branch: "postcondition not satisfied" on
        `final(self).wf()`, with ✘ on the queue clause of the ✔/✘ tree.
      - Full branch without counting the lost message: "postcondition not satisfied" on
        `final(self).wf()`, with ✘ on the clause about lost.
      - No proof steps at all: "postcondition not satisfied" on `final(self).wf()` and on the
        clause about `final(self).next@`.
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
// BEGIN SPEC
    fn publish(&mut self, m: u64)
        requires
            old(self).wf(),
            old(self).hist@.len() + 1 < 0x4000_0000_0000_0000,
        ensures
            final(self).wf(),
            final(self).depth() == old(self).depth(),
            final(self).hist@ == old(self).hist@.push(m),
            final(self).next@ == max(old(self).next@, final(self).hist@.len() - old(self).depth()),
            final(self).taken@ == old(self).taken@,
// END SPEC
    {
        let d = self.buf.len();
        let ghost q0 = self.queued();
        assert(q0.len() == self.len);
        if self.len < d {
            let mut k = self.head + self.len;
            if k >= d {
                k = k - d;
            }
            self.buf.set(k, m);
            self.len = self.len + 1;
            self.hist = Ghost(self.hist@.push(m));
            assert(self.queued() =~= q0.push(m));
            assert(self.queued() =~= self.hist@.subrange(self.next@, self.hist@.len() as int));
        } else {
            self.buf.set(self.head, m);
            self.head = if self.head + 1 == d { 0 } else { self.head + 1 };
            self.lost = self.lost + 1;
            self.next = Ghost(self.next@ + 1);
            self.hist = Ghost(self.hist@.push(m));
            // WHY: the last entry of the new queue is m, not an entry of q0.
            assert forall|i: int| 0 <= i < self.len - 1 implies self.queued()[i] == q0[i + 1] by {}
            assert(self.queued() =~= self.hist@.subrange(self.next@, self.hist@.len() as int));
        }
    }

    /* SKELETON · take
      1. Nothing queued: return None. Nothing to prove there.
      2. Otherwise name the old queue, and make its length known if step 5 is per index.    R3, R4
      3. Read the message in slot head, and tell the verifier which entry of the old queue it is. R6
      4. Remove it: move head round the ring, shrink len, and update the ledger. This message was
         delivered, so lost must not change.                                               R1, R2
      5. Prove wf's queue clause in the two moves of publish's step 5; for the first, the
         whole-sequence form and the per-index form both work.                         R4, R5, W1
      6. Return the message with the lost count.
      Checkpoints.
      - Step 5 per index, without the old queue's length: "assertion failed" on both of its asserts.
        The whole-sequence form does not need the length.
      - Without the assert of step 3: "postcondition not satisfied" on the `match r` clause, with ✘
        on `m == …` in the tree.
      - Without the first move of step 5: "assertion failed" on the second (and, if the length was
        not stated either, "postcondition not satisfied" on `final(self).wf()`). Without the second:
        "postcondition not satisfied" on `final(self).wf()`, ✘ on the queue clause.
      - With an extra lost + 1 in step 4: "postcondition not satisfied" twice, on
        `final(self).wf()` with ✘ on the clause about lost, and on the `match r` clause (the
        returned count is one too high; here the tree shows no ✘ for it).
    */
// BEGIN SPEC
    fn take(&mut self) -> (r: Option<(u64, u64)>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).depth() == old(self).depth(),
            final(self).hist@ == old(self).hist@,
            r is None <==> old(self).queued().len() == 0,
            match r {
                None => final(self).next@ == old(self).next@ && final(self).taken@ == old(self).taken@,
                Some((m, lost)) => {
                    &&& m == old(self).hist@[old(self).next@]
                    &&& lost == old(self).next@ - old(self).taken@
                    &&& final(self).next@ == old(self).next@ + 1
                    &&& final(self).taken@ == old(self).taken@ + 1
                },
            },
// END SPEC
    {
        if self.len == 0 {
            return None;
        }
        let ghost q0 = self.queued();
        assert(q0.len() == self.len);
        let m = self.buf[self.head];
        assert(m == q0[0]);
        self.head = if self.head + 1 == self.buf.len() { 0 } else { self.head + 1 };
        self.len = self.len - 1;
        self.next = Ghost(self.next@ + 1);
        self.taken = Ghost(self.taken@ + 1);
        assert forall|i: int| 0 <= i < self.len implies self.queued()[i] == q0[i + 1] by {}
        assert(self.queued() =~= self.hist@.subrange(self.next@, self.hist@.len() as int));
        Some((m, self.lost))
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The code is a few lines per branch. Decide first what happens to next, taken and lost in each of
    the three cases (free slot, full, take): wf's last clause tells you when lost moves (R1). The
    proof is about one clause only, the queue against the history (R5).
H2. publish: `let ghost q0 = self.queued();` (R4). Free slot: the new queue is q0 with m appended.
    Full: the write lands in the oldest message's slot, and the moved head makes that slot the
    newest: every entry but the last is q0's entry one further on. take: the message is q0[0] (R6),
    then every entry of the new queue is q0's entry one further on (W1). The "one further on" facts
    need q0's length first (R3); saying them with drop_first (R4) does not.
H3. Free slot: k = head + len, minus the depth if that is not below it; then
      assert(self.queued() =~= q0.push(m));
    Full: write at head, move head, lost + 1, next + 1, hist pushed; then
      assert forall|i: int| 0 <= i < self.len - 1 implies self.queued()[i] == q0[i + 1] by {}
    after `assert(q0.len() == self.len);` at the top, or, without that line,
      assert(self.queued() =~= q0.drop_first().push(m));
    Each branch ends with
      assert(self.queued() =~= self.hist@.subrange(self.next@, self.hist@.len() as int));
*/
