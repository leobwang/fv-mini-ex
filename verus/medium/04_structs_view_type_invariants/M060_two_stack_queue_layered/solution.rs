// M060 | Two-stack queue over a verified stack | 15-20 min | layered abstraction, impl View over inner views, Seq::reverse, transfer loop invariant, old(self) in a loop, mod privacy
// GOAL
//   `mod stack` (given, frozen, bodies included) is a verified Stack of u64 with private fields.
//   Its view s@ is a Seq<u64> whose LAST element is the top. For a Seq s: s.last() is its last
//   element, s.drop_last() is s without it, s.push(x) is s with x appended, s.drop_first() is s
//   without s[0], s.reverse() is s backwards, and s + t joins two sequences. `mod queue` builds a
//   first-in first-out Queue from two Stacks, front and back, using only Stack's pub fns. Its
//   view is q@ == front@.reverse() + back@: front read from the top down, then back from the
//   bottom up. So when front is non-empty the head q@[0] is front's top, and when back is
//   non-empty its top is the newest element. Implement push_back(x) (q@ gets x at the end),
//   pop_front() (None when q@ is empty, else Some(q@[0]) and q@ loses its head) and len() (q@.len(),
//   for a queue whose length fits in usize). Every pair of stacks is a valid queue, so Queue has
//   no invariant (neither a type invariant nor well_formed). new() and the client below the
//   modules are given and frozen; the client verifies from the contracts alone.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each method below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// Given: the lower layer. Its bodies are frozen too: Queue's proofs may use only these contracts.
// BEGIN SPEC
mod stack {
    use vstd::prelude::*;

    pub struct Stack {
        items: Vec<u64>,
    }

    impl View for Stack {
        type V = Seq<u64>;

        closed spec fn view(&self) -> Seq<u64> {
            self.items@
        }
    }

    impl Stack {
        pub fn new() -> (s: Stack)
            ensures s@ == Seq::<u64>::empty(),
        {
            Stack { items: Vec::new() }
        }

        pub fn push(&mut self, x: u64)
            ensures final(self)@ == old(self)@.push(x),
        {
            self.items.push(x);
        }

        pub fn pop(&mut self) -> (r: Option<u64>)
            ensures
                old(self)@.len() == 0 ==> r is None && final(self)@ == old(self)@,
                old(self)@.len() > 0 ==> r == Some(old(self)@.last()) && final(self)@ == old(self)@.drop_last(),
        {
            self.items.pop()
        }

        pub fn len(&self) -> (n: usize)
            ensures n == self@.len(),
        {
            self.items.len()
        }

        pub fn is_empty(&self) -> (b: bool)
            ensures b == (self@.len() == 0),
        {
            self.items.len() == 0
        }
    }
}

mod queue {
    use vstd::prelude::*;
    use super::stack::Stack;

    pub struct Queue {
        front: Stack,
        back: Stack,
    }

    impl View for Queue {
        type V = Seq<u64>;

        closed spec fn view(&self) -> Seq<u64> {
            self.front@.reverse() + self.back@
        }
    }

    impl Queue {
        pub fn new() -> (q: Queue)
            ensures q@ == Seq::<u64>::empty(),
        {
            Queue { front: Stack::new(), back: Stack::new() }
        }
// END SPEC

        /* SKELETON · push_back
          1. The newest element goes on top of back: call Stack's push on that field. Afterwards
             Verus knows back@ from push's ensures and front@ unchanged, nothing about the Vec
             inside. The view is front@.reverse() + back@, so appending to back@ appends to the
             whole view.                                                                       R1
          Checkpoints (measured on the solution). Without step 1 (the stub's empty body):
          "postcondition not satisfied" on `final(self)@ == old(self)@.push(x)`.
        */
// BEGIN SPEC
        pub fn push_back(&mut self, x: u64)
            ensures final(self)@ == old(self)@.push(x),
// END SPEC
        {
            self.back.push(x);
        }

        /* SKELETON · pop_front
          1. When front is non-empty, the head is front's top (s.reverse()[0] == s.last()). When
             front is empty, the head is back's bottom. So if front is empty, first
             move every element of back onto front, one pop and one push at a time: this
             reverses them, and back's oldest element ends on top of front.                   R2
          2. The move: while !self.back.is_empty(), with decreases self.back@.len(), and in the
             body a match on back's pop whose None arm does nothing.                     R3, W1
          3. Its invariant: one equation between the two stacks' views now and old(self)@, the
             queue at the start. Mid-move the pair is NOT the queue (front@.reverse() + back@ is
             wrong there), so do not use self@. Find the order in which to read the two stacks
             that keeps the elements in queue order at every step (push/reverse fact). At entry
             front is empty, so the equation must reduce to back@ == old(self)@.     R3, W1, (R2)
          4. After the `if`, return front's pop. Its ensures, with
             s.drop_last().reverse() == s.reverse().drop_first(), give both postconditions.   (R2)
          Checkpoints (measured on the solution). Without step 1's `if` (moving even when front
          is not empty): "invariant not satisfied before loop" on the invariant. Without step 2's
          decreases: "loop must have a decreases clause" on `while !self.back.is_empty()` (Verus
          stops before verifying). Without step 3 (no invariant): "postcondition not satisfied" on
          both ensures clauses, ✘ `r is None` and ✘ `(mut_ref_future(old(self))).view() =~=
          (mut_ref_current(old(self))).view().drop_first()`. With self@ == old(self)@ as the
          invariant: "invariant not satisfied at end of loop body" on it (unfolding self@ does
          not help: same error). The stub's None:
          "postcondition not satisfied" on the `old(self)@.len() > 0 ==> …` clause, ✘
          `!(r is None)`.
        */
// BEGIN SPEC
        pub fn pop_front(&mut self) -> (r: Option<u64>)
            ensures
                old(self)@.len() == 0 ==> r is None && final(self)@ == old(self)@,
                old(self)@.len() > 0 ==> r == Some(old(self)@[0]) && final(self)@ == old(self)@.drop_first(),
// END SPEC
        {
            if self.front.is_empty() {
                while !self.back.is_empty()
                    invariant
                        // WHY: mid-move the pair is not the queue (self@ fails here); the elements
                        // read back first, then front from its top down, stay in queue order.
                        self.back@ + self.front@.reverse() == old(self)@,
                    decreases self.back@.len(),
                {
                    match self.back.pop() {
                        Some(x) => self.front.push(x),
                        None => {}
                    }
                }
            }
            self.front.pop()
        }

        /* SKELETON · len
          1. Add the two stacks' lengths. front@.reverse() has front@'s length (R2). Each length
             is a usize, but their sum need not be one: only the requires bounds it.     R4, (R2)
          Checkpoints (measured on the solution). The stub's 0: "postcondition not satisfied" on
          `r == self@.len()`.
        */
// BEGIN SPEC
        pub fn len(&self) -> (r: usize)
            requires self@.len() <= usize::MAX,
            ensures r == self@.len(),
// END SPEC
        {
            self.front.len() + self.back.len()
        }
    }
}

// Given: a client of the upper layer. It sees neither Stack nor the Queue view's body; it verifies
// from the ensures of new, push_back, pop_front and len alone.
// BEGIN SPEC
use queue::Queue;

fn client() {
    let mut q = Queue::new();
    q.push_back(1);
    q.push_back(2);
    q.push_back(3);
    let a = q.pop_front();
    assert(a == Some(1u64));
    q.push_back(4);
    let b = q.pop_front();
    assert(b == Some(2u64));
    let n = q.len();
    assert(n == 2);
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Queue never sees a Vec: each method is a few calls of Stack's pub fns, and every fact comes
    from their ensures (R1). push_back and len are one line each; pop_front refills front from back
    when front is empty, with a loop like R3's and W1's.
H2. push_back pushes onto back (R1). len adds the two lengths (R4). pop_front: if front is empty,
    loop while back is not empty, popping back and pushing onto front (R3's loop, on fields as in
    W1); then return front's pop. The invariant is the queue read in a fixed order that the move
    does not change: back's elements first, then front's, in the order R2 gives a pushed-onto
    stack.
H3. if self.front.is_empty() {
        while !self.back.is_empty()
            invariant self.back@ + self.front@.reverse() == old(self)@,
            decreases self.back@.len(),
        { match self.back.pop() { Some(x) => self.front.push(x), None => {} } }
    }
    self.front.pop()
*/
