// H025 | Gap buffer text editor | 30-45 min | #[verifier::type_invariant], use_type_invariant, IndexMut on a field, field assignment order, subrange-concatenation view, copy loops, vec!, mod privacy
// GOAL
//   A gap buffer keeps an editor's text in one Vec<u8> buf with a hole, the gap, at the cursor.
//   Write s[i..j) for the cells i, …, j - 1 of s (s@.subrange(i, j)). `mod gap_buffer` holds
//   GapBuffer with private usize fields gs (gap start) and ge (gap end): buf[0..gs) is the text
//   before the cursor, buf[ge..buf.len()) the text after it, and the gap cells buf[gs..ge) hold
//   stale bytes that are not part of the text. Typing writes into the gap; when the gap is
//   empty, insert first grows buf to about twice its length (an O(n) copy), so typing costs
//   amortized O(1). Moving the cursor moves one byte across the gap (costs are described, not
//   verified). Frozen: the #[verifier::type_invariant] gs <= ge <= buf.len() (Verus checks it
//   at every struct literal and after every field write); the view g@ == (text, cursor) with
//   text == buf[0..gs) + buf[ge..buf.len()) (a Seq<u8>, + is concatenation) and cursor == gs (a
//   nat: the number of bytes before the cursor); capacity() == buf.len() and gap_len() ==
//   ge - gs; cursor_in_text(), which hands code outside the module the fact cursor <= text
//   length; the two clients below the module, which verify from the contracts alone.
//   Implement new(cap); move_left and move_right (same text, the cursor one byte left or right,
//   nothing at either end); grow(extra) (same view, a gap extra cells longer); insert(c) (c goes
//   in at the cursor, the cursor moves past it; grow first when the gap is empty);
//   delete_before (remove and return the byte before the cursor; None at the start).
//
// GUIDE
//   Entries R1–R8, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each method below has a SKELETON: the order in which those entries are used. grow's SKELETON
//   also plans the two milestones above it.
//   `./check verus H025` prints only the last 25 lines of Verus's output, so with several errors
//   the first ones are cut off; `./check -v verus H025` prints all of it.

use vstd::prelude::*;

verus! {

/* SKELETON · new
  Given (frozen, nothing to write): the struct, its view, inv, capacity(), gap_len() and
  cursor_in_text() (it asks for inv, so a client can learn cursor <= text length).
  1. One struct literal. buf is cap zeros (R1); the whole of buf is gap: gs = 0, ge = cap.        R1
     The literal is checked against inv from its own fields. Its text, buf[0..0) + buf[cap..cap),
     is empty, and Verus proves the Seq == of the ensures by itself, element by element.
  Checkpoints (measured on the solution). The stub's literal (Vec::new(), 0, 0): "postcondition
  not satisfied" on r.capacity() == cap and on r.gap_len() == cap. With ge: 0: "postcondition
  not satisfied" on r@.0 == Seq::<u8>::empty() (✘ r.view().0 =~= empty(): the text is cap
  zeros) and on r.gap_len() == cap.
*/
// BEGIN SPEC
mod gap_buffer {
    use vstd::prelude::*;

    pub struct GapBuffer {
        buf: Vec<u8>,
        gs: usize,
        ge: usize,
    }

    impl View for GapBuffer {
        type V = (Seq<u8>, nat);

        closed spec fn view(&self) -> (Seq<u8>, nat) {
            (
                self.buf@.subrange(0, self.gs as int) + self.buf@.subrange(
                    self.ge as int,
                    self.buf.len() as int,
                ),
                self.gs as nat,
            )
        }
    }

    impl GapBuffer {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            &&& self.gs <= self.ge
            &&& self.ge <= self.buf.len()
        }

        pub closed spec fn capacity(self) -> nat {
            self.buf.len() as nat
        }

        pub closed spec fn gap_len(self) -> nat {
            (self.ge - self.gs) as nat
        }

        // Given: inv's consequence for the view, exported to code outside the module (which
        // cannot ask for inv itself).
        pub fn cursor_in_text(&self)
            ensures
                self@.1 <= self@.0.len(),
        {
            proof { use_type_invariant(self); }
        }

        pub fn new(cap: usize) -> (r: GapBuffer)
            ensures
                r@.0 == Seq::<u8>::empty(),
                r@.1 == 0,
                r.capacity() == cap,
                r.gap_len() == cap,
// END SPEC
        {
            GapBuffer { buf: vec![0u8; cap], gs: 0, ge: cap }
        }

        /* SKELETON · move_left
          1. Ask for inv of self, a `&mut` reference: `proof { use_type_invariant(&*self); }`
             (E089, M051). Without it nothing bounds gs and ge.                                 (R2)
          2. Only when gs > 0: the byte before the cursor, buf[gs - 1], crosses the gap into its
             last cell, buf[ge - 1]. An IndexMut write into the field buf: allowed, because inv
             says nothing about the cells.                                                     R2
          3. Then both gap ends move one cell left. Each assignment re-checks inv with the other
             field still old. With an empty gap (gs == ge) only one order keeps gs <= ge after
             the first assignment.                                                              R3
          4. Nothing to prove about the text: it is the same bytes, and the Seq == of the ensures
             is proved by itself. W1 is the same shape on a shelf.                             W1
          Checkpoints. Without step 1: "precondition not satisfied" on the read buf[gs - 1] and
          "possible arithmetic underflow/overflow" on ge - 1. With the two assignments of step 3
          swapped: "value may fail to meet its declared type invariant after assignment" on the
          first one, ✘ (mut_ref_current(self)).gs <= (mut_ref_current(self)).ge. With
          use_type_invariant(self) instead of step 1's form: "this type is not a datatype".
        */
// BEGIN SPEC
        pub fn move_left(&mut self)
            ensures
                final(self)@.0 == old(self)@.0,
                final(self)@.1 == if old(self)@.1 > 0 { old(self)@.1 - 1 } else { 0 },
// END SPEC
        {
            proof { use_type_invariant(&*self); }
            if self.gs > 0 {
                let c = self.buf[self.gs - 1];
                let e = self.ge - 1;
                self.buf[e] = c;
                // WHY: with an empty gap, moving ge first would leave ge < gs for one line.
                self.gs = self.gs - 1;
                self.ge = self.ge - 1;
            }
        }

        /* SKELETON · move_right
          The mirror image of move_left.
          1. Ask for inv of self (step 1 of move_left).                                         (R2)
          2. Only when ge < buf.len(): the byte after the cursor, buf[ge], crosses the gap into
             its first cell, buf[gs].                                                          R2
          3. Then both gap ends move one cell right, in the order that keeps gs <= ge after the
             first assignment when the gap is empty.                                            R3
          Checkpoints. Without step 1: "precondition not satisfied" on the write into buf[gs],
          and "postcondition not satisfied" on the cursor clause. With the two assignments
          swapped: "value may fail to meet its declared type invariant after assignment",
          ✘ (mut_ref_current(self)).gs <= (mut_ref_current(self)).ge. Without the write:
          "postcondition not satisfied" on final(self)@.0 == old(self)@.0.
        */
// BEGIN SPEC
        pub fn move_right(&mut self)
            ensures
                final(self)@.0 == old(self)@.0,
                final(self)@.1 == if old(self)@.1 < old(self)@.0.len() {
                    old(self)@.1 + 1
                } else {
                    old(self)@.1
                },
// END SPEC
        {
            proof { use_type_invariant(&*self); }
            if self.ge < self.buf.len() {
                let c = self.buf[self.ge];
                let s = self.gs;
                self.buf[s] = c;
                self.ge = self.ge + 1;
                self.gs = self.gs + 1;
            }
        }

        // MILESTONE (optional: change or delete)
        // A fresh Vec of n cells whose first s cells are copies of b's first s cells.
        fn copy_front(b: &Vec<u8>, s: usize, n: usize) -> (nb: Vec<u8>)
            requires
                s <= b.len(),
                s <= n,
            ensures
                nb.len() == n,
                nb@.subrange(0, s as int) == b@.subrange(0, s as int),
        {
            let mut nb = vec![0u8; n];
            for i in 0..s
                invariant
                    s <= b.len(),
                    s <= n,
                    nb.len() == n,
                    forall|k: int| 0 <= k < i ==> nb[k] == b[k],
            {
                nb[i] = b[i];
            }
            nb
        }

        // MILESTONE (optional: change or delete)
        // Copy b[e..b.len()) into nb, d cells further right; nb's cells before e + d stay as
        // they were.
        fn copy_back(nb: &mut Vec<u8>, b: &Vec<u8>, e: usize, d: usize)
            requires
                e <= b.len(),
                old(nb).len() == b.len() + d,
            ensures
                final(nb).len() == old(nb).len(),
                final(nb)@.subrange(0, e + d) == old(nb)@.subrange(0, e + d),
                final(nb)@.subrange(e + d, final(nb).len() as int) == b@.subrange(
                    e as int,
                    b.len() as int,
                ),
        {
            for j in e..b.len()
                invariant
                    nb.len() == b.len() + d,
                    forall|k: int| 0 <= k < e + d ==> nb[k] == old(nb)[k],
                    forall|k: int| e <= k < j ==> nb[k + d] == b[k],
            {
                nb[j + d] = b[j];
            }
        }

        /* SKELETON · grow
          Milestones first (above), then grow.
          1. copy_front: n zeros (R1), then a for loop over 0..s that copies b[i] into nb[i].
             Invariants: the requires the body needs, restated; nb's length; every cell copied
             so far is right (R4). The subrange == of the ensures then follows by itself.       R4
          2. copy_back: a for loop over e..b.len() that copies b[j] into nb[j + d]. Invariants:
             nb's length as b.len() + d, which also rules out overflow of j + d (R6); a FRAME,
             the cells before e + d still hold their old values (R5); every cell written so far
             is right.                                                                      R5, R6
          3. grow: ask for inv (R2's line), then copy_front with n the new capacity, then
             copy_back from the gap end with d = extra (W2 is the same pair of loops). The text
             before the gap stays at the front and the text after it moves extra cells right.  W2
          4. Assign the two fields (R7). Each assignment re-checks inv with the other field
             still old: the new buf is longer, so one order is valid after each line.            R7
          Checkpoints. Without step 3's ask: "precondition not satisfied" at both milestone
          calls, on s <= b.len() and on e <= b.len(). With the two assignments swapped: "value
          may fail to meet its declared type invariant after assignment",
          ✘ (mut_ref_current(self)).ge <= spec_vec_len((mut_ref_current(self)).buf). Without
          the copy_back call: "postcondition not satisfied" on final(self)@ == old(self)@.
          In copy_front, without a restated requires: "precondition not satisfied" on
          nb[i] = b[i]; without nb.len() == n: the same error, plus "postcondition not
          satisfied" on both ensures; without the copied-so-far invariant: "postcondition not
          satisfied" on the subrange ==. In copy_back, without nb.len() == b.len() + d:
          "possible arithmetic underflow/overflow" on j + d (✘ j + d < 18446744073709551616)
          with "precondition not satisfied" there and "postcondition not satisfied" on the first
          two ensures; without the frame: "postcondition not satisfied" on the second ensures;
          without the written-so-far invariant: on the third.
        */
// BEGIN SPEC
        pub fn grow(&mut self, extra: usize)
            requires
                old(self).capacity() + extra <= usize::MAX,
            ensures
                final(self)@ == old(self)@,
                final(self).capacity() == old(self).capacity() + extra,
                final(self).gap_len() == old(self).gap_len() + extra,
// END SPEC
        {
            proof { use_type_invariant(&*self); }
            let mut nb = Self::copy_front(&self.buf, self.gs, self.buf.len() + extra);
            Self::copy_back(&mut nb, &self.buf, self.ge, extra);
            self.buf = nb;
            self.ge = self.ge + extra;
        }

        /* SKELETON · insert
          1. Ask for inv of self.                                                               (R2)
          2. When the gap is empty (gs == ge), grow it first. grow requires capacity() + extra
             <= usize::MAX. With an empty gap, capacity() is the text length (inside the module
             the view's body is known), and the requires bounds that below usize::MAX / 2. So
             doubling, extra = buf.len() + 1, is safe. The + 1 is for a buffer of capacity 0
             (new(0)): extra = buf.len() would grow it by 0 cells and leave the gap empty.
          3. After the call, step 1's facts were about the old value: what you know about the new
             one is grow's ensures (R8). Here they are enough: the view, capacity() and
             gap_len() pin gs < ge <= buf.len(), so no second ask is needed. (Asking again is
             never wrong.)                                                                       R8
          4. Write c into the gap's first cell, buf[gs] (R2), and move gs one cell right. The
             gap is not empty here, so either order of the two lines is valid.                   R2
          Checkpoints (count the errors with `./check -v`: the plain ./check cuts off the first).
          Without step 1, three errors: "precondition not satisfied" at the grow call, on
          capacity() + extra <= usize::MAX; at the write into buf[gs], "value may fail to meet
          its declared type invariant after mutation" (checked at the end of vec_index_mut) and
          "precondition not satisfied" (tree: s < … .view().len()). Without
          step 2: "precondition not satisfied" on the write into buf[gs], and "value may fail to
          meet its declared type invariant after assignment" on gs's assignment
          (✘ (mut_ref_current(self)).gs <= (mut_ref_current(self)).ge). With extra =
          buf.len() (no + 1): the same two errors, from the capacity-0 case.
        */
// BEGIN SPEC
        pub fn insert(&mut self, c: u8)
            requires
                old(self)@.0.len() < usize::MAX / 2,
            ensures
                final(self)@.0 == old(self)@.0.subrange(0, old(self)@.1 as int) + seq![c]
                    + old(self)@.0.subrange(old(self)@.1 as int, old(self)@.0.len() as int),
                final(self)@.1 == old(self)@.1 + 1,
// END SPEC
        {
            proof { use_type_invariant(&*self); }
            if self.gs == self.ge {
                let extra = self.buf.len() + 1;
                self.grow(extra);
            }
            let s = self.gs;
            self.buf[s] = c;
            self.gs = self.gs + 1;
        }

        /* SKELETON · delete_before
          1. Ask for inv of self.                                                               (R2)
          2. At the start (gs == 0) return None and change nothing. Otherwise read the byte
             before the cursor, buf[gs - 1], and move gs one cell left: that cell joins the gap,
             so nothing needs erasing. Return the byte in Some.                                 (R3)
          Checkpoints. Without step 1: "precondition not satisfied" on the read buf[gs - 1],
          and "value may fail to meet its declared type invariant after assignment" on gs's
          assignment.
        */
// BEGIN SPEC
        pub fn delete_before(&mut self) -> (r: Option<u8>)
            ensures
                old(self)@.1 == 0 ==> r == None::<u8> && final(self)@ == old(self)@,
                old(self)@.1 > 0 ==> r == Some(old(self)@.0[old(self)@.1 - 1])
                    && final(self)@.0 == old(self)@.0.subrange(0, old(self)@.1 - 1)
                        + old(self)@.0.subrange(old(self)@.1 as int, old(self)@.0.len() as int)
                    && final(self)@.1 == old(self)@.1 - 1,
// END SPEC
        {
            proof { use_type_invariant(&*self); }
            if self.gs == 0 {
                None
            } else {
                let c = self.buf[self.gs - 1];
                self.gs = self.gs - 1;
                Some(c)
            }
        }
    }
}

// Given: two clients outside the module. They cannot see the fields, the view's body or inv;
// they verify from the ensures alone. client runs one trace (the bytes 104, 105 and 33 are 'h',
// 'i' and '!'). client_any holds an arbitrary buffer: cursor_in_text's ensures is what turns
// insert's ensures into "the text grew by one byte".
// BEGIN SPEC
use gap_buffer::GapBuffer;

fn client() {
    let mut g = GapBuffer::new(2);
    g.insert(104);
    g.insert(105);
    g.move_left();
    g.insert(33);
    let r = g.delete_before();
    assert(r == Some(33u8));
    assert(g@.0 == seq![104u8, 105u8]);
    assert(g@.1 == 1);
}

fn client_any(g: &mut GapBuffer)
    requires
        old(g)@.0.len() < 1000,
{
    g.cursor_in_text();
    let ghost t = g@.0;
    g.insert(7);
    assert(g@.0.len() == t.len() + 1);
    assert(g@.0[old(g)@.1 as int] == 7u8);
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. new is one literal (R1); every &mut self method starts with use_type_invariant(&*self)
    (R2). The cursor moves by copying ONE byte across the gap with an IndexMut write (R2), then
    moving both gap ends (R3: in which order?). grow builds a longer Vec in the two milestones
    (R4, R5, R6: W2 is the pattern) and swaps it in (R7). insert grows only when the gap is
    empty, and then R8 says what is known after the call.
H2. move_left: buf[ge - 1] = buf[gs - 1], then gs before ge. move_right: buf[gs] = buf[ge], then
    ge before gs. grow: copy_front(&buf, gs, buf.len() + extra), copy_back(.., ge, extra), then
    buf before ge (the longer buf first). insert: grow by buf.len() + 1 when gs == ge, then
    buf[gs] = c and gs + 1. delete_before: read buf[gs - 1], then gs - 1.
H3. copy_front invariant: s <= b.len(), s <= n, nb.len() == n,
        forall|k: int| 0 <= k < i ==> nb[k] == b[k]
    copy_back invariant: nb.len() == b.len() + d,
        forall|k: int| 0 <= k < e + d ==> nb[k] == old(nb)[k],
        forall|k: int| e <= k < j ==> nb[k + d] == b[k]
    grow body: let mut nb = Self::copy_front(&self.buf, self.gs, self.buf.len() + extra);
        Self::copy_back(&mut nb, &self.buf, self.ge, extra);
        self.buf = nb; self.ge = self.ge + extra;
*/
