// M062 | Default method verified once | 10-15 min | trait default method, abstract spec fns, &mut self loop invariant, subrange, inherited method
// GOAL
//   A Sink holds the bytes contents() (a Seq<u8>) and has a capacity cap() (a nat); put(b) appends
//   one byte when there is room. Write the trait's default method put_all(xs): append the prefix
//   xs[0..k) of xs, for the largest k that fits, and return k. The body is verified once, from the
//   trait's contracts alone, and every impl inherits it (Sink's items are fixed: the frozen impl
//   for Closed, a sink with no room, must still compile). Then implement Sink for BoundedLog
//   (contents = buf@, cap = the cap field) without writing put_all. It needs no well-formedness
//   predicate: put_all requires contents().len() <= cap(). Use the inherited put_all in
//   fill_four: on an empty log of capacity 4, it puts exactly the first 4 bytes of xs.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The default method, the impl and the function below each have a SKELETON: the order in which
//   those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · put_all
  The body is checked once, for an unknown Self: contents() and cap() have no body here, and the
  only facts are Sink's requires and the ensures of the methods you call.                      R1
  1. A counter k: usize from 0, and one `while` loop. Its guard: k < xs.len(), and the sink still
     has room, asked in exec code through len_exec() and cap_exec(). In the body the guard
     gives put's requires; after the loop its negation is known.                               R2
  2. Body: put(xs[k]), then k = k + 1. decreases xs.len() - k.
  3. Invariants. self changes in the loop, so only the invariant describes it:
       k <= xs.len()                                for the first ensures
       the capacity is the one at entry             self.cap() == old(self).cap()              R3
       the bytes so far: contents() is the old contents followed by xs[0..k), as a subrange   R4
       the room bound, restated from `requires`     contents().len() <= cap()                  R5
  4. After the loop: the negated guard is "k == xs.len() or no room left"; with the room bound
     that is the last ensures. Return k.
  Checkpoints. Without the room test in the guard: "precondition not satisfied" at the call of
  put (and the room bound "not satisfied at end of loop body"). Without the R3 invariant:
  "postcondition not satisfied" on `final(self).cap() == old(self).cap()`. Without the R4
  invariant: the same on the contents ensures. Without the R5 invariant: the same on the last two
  ensures. No assert is needed: the verifier sees by itself that putting xs[k] extends the
  subrange by one.
*/
// BEGIN SPEC
trait Sink {
    spec fn contents(&self) -> Seq<u8>;

    spec fn cap(&self) -> nat;

    fn len_exec(&self) -> (n: usize)
        ensures
            n == self.contents().len(),
    ;

    fn cap_exec(&self) -> (n: usize)
        ensures
            n == self.cap(),
    ;

    fn put(&mut self, b: u8)
        requires
            self.contents().len() < self.cap(),
        ensures
            final(self).contents() == old(self).contents().push(b),
            final(self).cap() == old(self).cap(),
    ;

    fn put_all(&mut self, xs: &Vec<u8>) -> (k: usize)
        requires
            self.contents().len() <= self.cap(),
        ensures
            k <= xs.len(),
            final(self).cap() == old(self).cap(),
            final(self).contents() == old(self).contents() + xs@.subrange(0, k as int),
            final(self).contents().len() <= final(self).cap(),
            k == xs.len() || final(self).contents().len() == final(self).cap(),
// END SPEC
    {
        let mut k: usize = 0;
        while k < xs.len() && self.len_exec() < self.cap_exec()
            invariant
                k <= xs.len(),
                self.cap() == old(self).cap(),  // WHY: in the loop only the invariant describes self
                self.contents() == old(self).contents() + xs@.subrange(0, k as int),
                self.contents().len() <= self.cap(),  // WHY: turns "no room" into "full" at the exit
            decreases xs.len() - k,
        {
            self.put(xs[k]);
            k = k + 1;
        }
        k
    }
// BEGIN SPEC
}

struct BoundedLog {
    buf: Vec<u8>,
    cap: usize,
}

// A sink that is always full. Frozen whole: it fixes Sink's items, and it inherits put_all too.
struct Closed;

impl Sink for Closed {
    spec fn contents(&self) -> Seq<u8> {
        Seq::empty()
    }

    spec fn cap(&self) -> nat {
        0
    }

    fn len_exec(&self) -> (n: usize) {
        0
    }

    fn cap_exec(&self) -> (n: usize) {
        0
    }

    fn put(&mut self, b: u8) {
    }
}
// END SPEC

/* SKELETON · BoundedLog's len_exec, cap_exec and put
  Each fn has Sink's contract with contents() == self.buf@ and cap() == self.cap as nat (the
  bodies below are known inside the impl). Write len_exec, cap_exec and put only: put_all is
  inherited, already verified.                                                                  R6
  1. len_exec and cap_exec: return the matching field (or its length).
  2. put: push b onto buf. The trait's requires is not needed for the push itself.
  Checkpoints. With a body left as the stub: "postcondition not satisfied", pointing at that
  fn's `ensures` in the trait.
*/
impl Sink for BoundedLog {
    // BEGIN SPEC
    spec fn contents(&self) -> Seq<u8> {
        self.buf@
    }

    spec fn cap(&self) -> nat {
        self.cap as nat
    }
    // END SPEC

    fn len_exec(&self) -> (n: usize) {
        self.buf.len()
    }

    fn cap_exec(&self) -> (n: usize) {
        self.cap
    }

    fn put(&mut self, b: u8) {
        self.buf.push(b);
    }
}

/* SKELETON · fill_four
  1. Call log.put_all(xs) and return its result. BoundedLog inherits put_all, so the call has
     Sink's contract, with contents() and cap() unfolded to BoundedLog's fields.                R6
  2. Nothing else: from the ensures, either k == xs.len() (and then the room bound gives
     k <= 4, so k == 4), or the log is full (so k == 4).                                       W2
  Checkpoints. Without the call (returning 4): "postcondition not satisfied" on the buf ensures.
*/
// BEGIN SPEC
fn fill_four(log: &mut BoundedLog, xs: &Vec<u8>) -> (k: usize)
    requires
        log.buf.len() == 0,
        log.cap == 4,
        xs.len() >= 4,
    ensures
        k == 4,
        final(log).buf@ == xs@.subrange(0, 4),
// END SPEC
{
    log.put_all(xs)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. put_all is generic over every Sink (R1): loop while there are bytes left and room, asked
    through len_exec / cap_exec in the guard (R2), putting one byte per pass. The impl is three
    one-liners, and fill_four is one call (R6, W2).
H2. The loop changes self, so the invariant must say everything the ensures need about it: the
    cap is unchanged (R3), the contents so far as old contents + a subrange of xs (R4), and the
    room bound contents().len() <= cap() (R5), which turns "no room" into "full" after the loop.
H3. guard:      k < xs.len() && self.len_exec() < self.cap_exec()
    invariant:  k <= xs.len(), self.cap() == old(self).cap(),
                self.contents().len() <= self.cap(),
                self.contents() == old(self).contents() + xs@.subrange(0, k as int),
*/
