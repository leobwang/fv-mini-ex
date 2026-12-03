// M049 | Stack with a Seq view | 10-15 min | impl View, closed spec fn view, &mut self, final(self)
// GOAL
//   Give Stack an abstract view (a Seq, top = last element) and implement its methods so
//   that the contracts, stated only in terms of the view, hold.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The view and the methods below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · view
  1. The view says which Seq a Stack stands for, with the top of the stack as the LAST element
     (R1). Stack has one field, a Vec, and a Vec already has a Seq view of its own: build the view
     from it so that the top is the Vec's last element. Every contract below is stated on the view
     only (s@, self@, old(self)@, final(self)@), and in this module the methods see the view's body
     (it is `closed` only to other modules), so this one line decides what each method must do to
     `items`.
  Checkpoints (measured with the solution's methods). With the stub's Seq::empty(): "postcondition
  not satisfied" on push, on pop's empty case and on peek's `self@.len() == 0 ==> r is None`
  (✘ `r is None`), and on len; new still verifies. With a view one element longer than items@
  (`self.items@.push(0)`): new fails as well, and so does every method.
*/
// BEGIN SPEC
struct Stack {
    items: Vec<u64>,
}

impl View for Stack {
    type V = Seq<u64>;

    closed spec fn view(&self) -> Seq<u64>
// END SPEC
    {
        self.items@
    }
}

impl Stack {
    /* SKELETON · new
      Given (no hole, nothing to write): an empty Vec. Vec::new() gives items@ == Seq::empty(), so
      once the view is right (R1) new verifies as it is.
      Checkpoint. With a view one element longer than items@ (`self.items@.push(0)`):
      "postcondition not satisfied" on `s@ == Seq::<u64>::empty()`.
    */
    // BEGIN SPEC
    fn new() -> (s: Stack)
        ensures s@ == Seq::<u64>::empty(),
    // END SPEC
    {
        Stack { items: Vec::new() }
    }

    /* SKELETON · push
      1. In a `&mut self` method the ensures compares the value at the end, final(self)@, with the
         value at the start, old(self)@ (R2). Change the field: push x onto items with the Vec's
         own push. With the view built from items@ that is old(self)@.push(x) exactly.
      Checkpoint. With the body left empty (the stub): "postcondition not satisfied" on
      `final(self)@ == old(self)@.push(x)`.
    */
    // BEGIN SPEC
    fn push(&mut self, x: u64)
        ensures final(self)@ == old(self)@.push(x),
    // END SPEC
    {
        self.items.push(x);
    }

    /* SKELETON · pop
      1. Vec's pop already has the contract the spec asks for, stated on items@ (R4): on a
         non-empty Vec it returns Some(last) and leaves drop_last, on an empty one it returns None
         and changes nothing. With the view built from items@, that is the spec on self@ (R3 reads
         `r is None` and `r == Some(..)`).
      2. Return its Option as it is: no match, no unwrap.
      Checkpoint. Returning None (the stub): "postcondition not satisfied" on the clause
      `old(self)@.len() > 0 ==> r == Some(old(self)@.last()) && …`, with ✘ `!(r is None)`.
    */
    // BEGIN SPEC
    fn pop(&mut self) -> (r: Option<u64>)
        ensures
            old(self)@.len() == 0 ==> r is None && final(self)@ == old(self)@,
            old(self)@.len() > 0 ==> r == Some(old(self)@.last()) && final(self)@ == old(self)@.drop_last(),
    // END SPEC
    {
        self.items.pop()
    }

    /* SKELETON · peek
      1. Split on whether items is empty (R3): the empty case returns None.
      2. Otherwise read the last element, items[items.len() - 1] (R5): it is self@.last(). Return
         it wrapped in Some. A `&self` method changes nothing, so its contract uses plain self@
         (the verifier's ✔/✘ trees print that self as old(self)).
      Checkpoints. Without the guard of step 1 (only the read of step 2): "possible arithmetic
      underflow/overflow" on `self.items.len() - 1`. Reading items[0] instead of the last element:
      "postcondition not satisfied" on `self@.len() > 0 ==> r == Some(self@.last())`.
    */
    // BEGIN SPEC
    fn peek(&self) -> (r: Option<u64>)
        ensures
            self@.len() == 0 ==> r is None,
            self@.len() > 0 ==> r == Some(self@.last()),
    // END SPEC
    {
        if self.items.len() == 0 {
            None
        } else {
            Some(self.items[self.items.len() - 1])
        }
    }

    /* SKELETON · len
      1. The view has exactly as many elements as items (R1): return the Vec's own len.
      Checkpoint. Returning 0 (the stub): "postcondition not satisfied" on `n == self@.len()`.
    */
    // BEGIN SPEC
    fn len(&self) -> (n: usize)
        ensures n == self@.len(),
    // END SPEC
    {
        self.items.len()
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The view is the abstraction of the representation (R1): which Seq does the Vec `items` already
    stand for? Once the view is chosen, each method is the matching Vec operation (W1–W3 do the
    same on a view built from two Vecs).
H2. Let the view be items' own view. Then push is the Vec's push on the field (R2); pop is the
    Vec's pop, whose contract is already the spec (R4, R3); peek guards the empty case and reads
    the last element (R3, R5); len is the Vec's len.
H3. closed spec fn view(&self) -> Seq<u64> { self.items@ }
    push: self.items.push(x);   pop: self.items.pop()
*/
