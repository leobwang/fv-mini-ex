// H022 | Ring buffer queue | 30-60 min | struct invariant, View, Seq::new, wrap-around indices, &mut self
// GOAL
//   Implement a fixed-capacity FIFO queue on a circular Vec. The abstract value (view) is the
//   Seq of queued elements, front first. You also write the struct invariant well_formed: make it
//   strong enough that every method can be verified against the view.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   well_formed and the five methods below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · well_formed
  The struct invariant. Every method requires it and must give it back (R2), so it is where the
  facts about head and len live that the index computations rely on (R1). One `&&&` conjunct each:
    the head is a valid slot of buf     pop_front reads buf[head]; phys_index subtracts head      R1
    the queue fits in buf               get passes an index below len to phys_index; pop_front's
                                        view needs it too                                         R1
    (buf is non-empty: implied by the head clause, harmless to state as well)
  It needs only buf.len(), head and len; phys and capacity stay as they are (frozen).
  Checkpoints (measured with the solution's methods). Without the head clause: "possible arithmetic
  underflow/overflow" on the subtraction in phys_index, and "precondition not satisfied" on the
  read of buf[head] and on the next_index call in pop_front. Without the length
  clause: "precondition not satisfied" on the phys_index call in get, and "postcondition not
  satisfied" on pop_front's `final(self)@ == old(self)@.drop_first()`.
*/
// BEGIN SPEC
struct RingBuffer {
    buf: Vec<u64>,
    head: usize,
    len: usize,
}

impl RingBuffer {
    spec fn capacity(&self) -> nat {
        self.buf.len() as nat
    }

    /// Physical position of logical index i (no `%`, so arithmetic stays linear).
    spec fn phys(&self, i: int) -> int {
        if self.head + i < self.buf.len() {
            self.head + i
        } else {
            self.head + i - self.buf.len()
        }
    }

    /// The struct invariant: you choose the body.
    spec fn well_formed(&self) -> bool
// END SPEC
    {
        &&& self.buf.len() > 0
        &&& self.head < self.buf.len()
        &&& self.len <= self.buf.len()
    }
}

/* SKELETON · new
  1. A buffer of cap slots: `vec![0u64; cap]` (R4). The zeros are never read: the view shows none.
  2. Return a struct literal with head and len both 0. The view is then Seq::new(0, …), the empty
     Seq, which the verifier sees by itself (R3), and well_formed holds if its clauses hold at 0.
  Checkpoint. With Vec::new() in step 1: "postcondition not satisfied" on `r.well_formed()` and on
  `r.capacity() == cap`.
*/
// BEGIN SPEC
impl View for RingBuffer {
    type V = Seq<u64>;

    closed spec fn view(&self) -> Seq<u64> {
        Seq::new(self.len as nat, |i: int| self.buf[self.phys(i)])
    }
}

impl RingBuffer {
    fn new(cap: usize) -> (r: RingBuffer)
        requires
            cap > 0,
        ensures
            r.well_formed(),
            r@ == Seq::<u64>::empty(),
            r.capacity() == cap,
// END SPEC
    {
        RingBuffer { buf: vec![0u64; cap], head: 0, len: 0 }
    }

    /* SKELETON · len
      1. The view has exactly len elements (Seq::new's length, R3): return the field.
      Checkpoint. Returning 0 (the stub): "postcondition not satisfied" on `r == self@.len()`.
    */
// BEGIN SPEC
    fn len(&self) -> (r: usize)
        requires
            self.well_formed(),
        ensures
            r == self@.len(),
// END SPEC
    {
        self.len
    }

    /* SKELETON · get
      1. Logical index i sits in slot phys(i). Compute the slot with the milestone phys_index, then
         read buf there. i < self@.len() says i < len (R3), and well_formed's length clause (R1)
         makes i a valid argument of phys_index.
      2. phys_index itself: never compute head + i, which may overflow; compare i with the room
         left after head instead (R5), and wrap when i does not fit there.
      Checkpoint. With `self.buf[self.head + i]` in step 1: "possible arithmetic underflow/overflow"
      and "precondition not satisfied" on that line, and "postcondition not satisfied" on
      `r == self@[i as int]`.
    */
// BEGIN SPEC
    fn get(&self, i: usize) -> (r: u64)
        requires
            self.well_formed(),
            i < self@.len(),
        ensures
            r == self@[i as int],
// END SPEC
    {
        let k = self.phys_index(i);
        self.buf[k]
    }

    /* SKELETON · push_back
      1. The new element is logical index len, so its slot is phys_index(len); the requires make
         len < capacity (R3).
      2. Write it there with set through &mut self (R6), then grow len by one. W1 is the same pair
         on a stack without wrap-around.
      3. Nothing more: the verifier checks the ensures on the view element by element (R6), and
         well_formed and the capacity carry over (R2).
      Checkpoints. Without the write, or without the len update: "postcondition not satisfied" on
      `final(self)@ == old(self)@.push(x)`. With `self.head + self.len` as the slot: "possible
      arithmetic underflow/overflow" there, and "precondition not satisfied" on the set.
    */
// BEGIN SPEC
    fn push_back(&mut self, x: u64)
        requires
            old(self).well_formed(),
            old(self)@.len() < old(self).capacity(),
        ensures
            final(self).well_formed(),
            final(self).capacity() == old(self).capacity(),
            final(self)@ == old(self)@.push(x),
// END SPEC
    {
        let k = self.phys_index(self.len);
        self.buf.set(k, x);
        self.len = self.len + 1;
    }

    /* SKELETON · pop_front
      1. Read the front: logical index 0 is slot head (R3). Read before you move head (W2).
      2. Move head to the next slot with the milestone next_index, which wraps to 0 at the end of
         buf, so head stays a valid slot and well_formed comes back (R1, R2).
      3. Shrink len by one and return what step 1 read.
      Checkpoints. Without step 2: "postcondition not satisfied" on
      `final(self)@ == old(self)@.drop_first()`. With `self.head + 1` in step 2: "postcondition not
      satisfied" on `final(self).well_formed()`, ✘ on well_formed's head clause. Reading after the
      move: "postcondition not satisfied" on `r == old(self)@[0]`.
    */
// BEGIN SPEC
    fn pop_front(&mut self) -> (r: u64)
        requires
            old(self).well_formed(),
            old(self)@.len() > 0,
        ensures
            final(self).well_formed(),
            final(self).capacity() == old(self).capacity(),
            r == old(self)@[0],
            final(self)@ == old(self)@.drop_first(),
// END SPEC
    {
        let r = self.buf[self.head];
        self.head = self.next_index(self.head);
        self.len = self.len - 1;
        r
    }

    // MILESTONE (optional: change or delete)
    // Overflow-safe exec version of phys.
    fn phys_index(&self, i: usize) -> (r: usize)
        requires
            self.well_formed(),
            i < self.buf.len(),
        ensures
            r == self.phys(i as int),
            r < self.buf.len(),
    {
        let t = self.buf.len() - self.head;
        if i < t { self.head + i } else { i - t }
    }

    // MILESTONE (optional: change or delete)
    // The slot after k, wrapping to 0 at the end of buf.
    fn next_index(&self, k: usize) -> (r: usize)
        requires
            self.well_formed(),
            k < self.buf.len(),
        ensures
            r < self.buf.len(),
            r == if k + 1 == self.buf.len() { 0 } else { k + 1 },
    {
        if k + 1 == self.buf.len() { 0 } else { k + 1 }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start with well_formed: list what get, push_back and pop_front need to know about head and len
    (R1); every method then requires it and gives it back (R2). The two milestones carry the
    wrap-around: phys_index (logical index to slot, without overflow, R5) and next_index (the slot
    after k). With them every method is 1-3 lines.
H2. well_formed: head is a valid slot and len fits in buf. new: vec![0u64; cap] (R4). push_back is
    W1's push with the slot phys_index(len); pop_front is W2's skip with head moved by next_index
    and len shrunk. phys_index compares i with buf.len() - head (never overflows, R5) instead of
    computing head + i. The view equalities need no proof of their own (R6).
H3. well_formed: `&&& self.buf.len() > 0 &&& self.head < self.buf.len() &&& self.len <= self.buf.len()`.
    phys_index: `let t = self.buf.len() - self.head; if i < t { self.head + i } else { i - t }`.
    push_back starts `let k = self.phys_index(self.len);`; pop_front reads `self.buf[self.head]`
    before `self.head = self.next_index(self.head);`.
*/
