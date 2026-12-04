// M089 | DMA buffer handoff | 15-20 min | Tracked<Option<PointsTo>> field, tracked_take, Ghost field, moving a permission through calls, wf
// GOAL
//   DMA (direct memory access): a device works on a memory buffer by itself, and the CPU must
//   keep out while it does. The model is one-descriptor DMA, run sequentially (no timing, no
//   queues, no interrupts): submit hands the buffer to the device; complete does the device's
//   work and hands the buffer back holding dev_result(x) = x / 2 (the device halves the sample),
//   where x is the value it held at submit. The buffer is a cell c: PCell<u64> (vstd::cell::pcell:
//   it always holds a value). Reading or writing it needs its permission p: PointsTo<u64>, a
//   tracked value (p.id() == c.id(); the contents are *p.value()). Whoever holds p owns the
//   buffer. Module `dma` (frozen) keeps the fields of Dma private: held keeps p while the device
//   owns it (None when idle), busy is the exec flag, buf the CellId of the one buffer it serves,
//   pending the value submitted (ghost). Outside dma they are seen only through the closed spec
//   fns busy(), buf(), pending() and wf(); wf() says busy tells the truth, and a held permission
//   is for buf and holds pending. Implement submit and complete (inside dma), then the client
//   run_again (outside it): collect the device's result and submit it for a second pass. Outside
//   dma no code can reach held, so the CPU reads c only through a permission complete hands back.
//   Your code may not write `pub` or `impl`, so a helper added inside dma cannot hand anything
//   (a field, the permission) out of it.
// BANNED: pub, impl
//
// GUIDE
//   Entries R1–R5 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::cell::pcell::{PCell, PointsTo};
use vstd::cell::CellId;

verus! {

// BEGIN SPEC
mod dma {
    use vstd::prelude::*;
    use vstd::cell::pcell::{PCell, PointsTo};
    use vstd::cell::CellId;

    pub open spec fn dev_result(x: u64) -> u64 {
        x / 2
    }

    pub struct Dma {
        held: Tracked<Option<PointsTo<u64>>>,
        busy: bool,
        buf: Ghost<CellId>,
        pending: Ghost<u64>,
    }

    impl Dma {
        pub closed spec fn busy(&self) -> bool {
            self.busy
        }

        pub closed spec fn buf(&self) -> CellId {
            self.buf@
        }

        pub closed spec fn pending(&self) -> u64 {
            self.pending@
        }

        pub closed spec fn wf(&self) -> bool {
            &&& self.busy <==> self.held@ is Some
            &&& self.held@ is Some ==> {
                &&& self.held@->0.id() == self.buf@
                &&& *self.held@->0.value() == self.pending@
            }
        }
// END SPEC

        /* SKELETON · submit
          submit and complete sit inside module dma, so their bodies may use the private fields,
          and there the closed spec fns unfold to them. The Dma is behind &mut self; the
          permission p is owned here (passed by value). No code can make a PointsTo for buf from
          nothing, so the permission that wf() wants inside held must be p itself.
          1. Record the value submitted in the ghost field pending: assign it a Ghost(..) of a
             spec expression about p (R1). Exec code may build a Ghost from spec code.            R1
          2. Hand p to the device: put it in held as Tracked(Some(p)) (R2). held was None (wf()
             and !busy), so nothing is overwritten.                                               R2
          3. Set busy, so that wf() holds again (R2).                                             R2
          Checkpoints (measured on the solution). Without step 2: "postcondition not satisfied"
          on `final(self).wf()` (p is dropped, silently). Without step 3: the same on
          `final(self).wf()` and on `final(self).busy()`. Without step 1: on `final(self).wf()`
          and on `final(self).pending() == *p.value()`. `Ghost(p.value())`: E0308 "mismatched
          types" (value() returns &u64: write `*p.value()`). `self.held@ = Some(p);`: "cannot
          access proof-mode place in executable context" (`@` is a spec copy). Step 1 after step
          2 also verifies: spec code may still name a p that has been moved.
        */
        // BEGIN SPEC
        pub fn submit(&mut self, Tracked(p): Tracked<PointsTo<u64>>)
            requires
                old(self).wf(),
                !old(self).busy(),
                p.id() == old(self).buf(),
            ensures
                final(self).wf(),
                final(self).busy(),
                final(self).buf() == old(self).buf(),
                final(self).pending() == *p.value(),
        // END SPEC
        {
            self.pending = Ghost(*p.value());
            self.held = Tracked(Some(p));
            self.busy = true;
        }

        /* SKELETON · complete
          The permission sits in the Tracked field self.held, behind &mut self: no pattern can
          move it out, but .borrow_mut() lends the Option inside, and tracked_take takes the
          permission out of it, leaving None. wf() and busy say it is there, is for buf
          (== c.id()) and holds pending. The stub returns the permission of a brand-new cell: it
          type-checks, but it is not c's.
          1. Take the permission out of held into a `let tracked mut` local (R3).                 R3
          2. Do the device's work through that local: read the cell, then write back the result
             (R4). dev_result is a spec fn, which exec code cannot call: compute its body.        R4
          3. Clear busy (wf(): busy iff held is Some) and return the permission as Tracked(..).   R2
          Checkpoints (measured on the solution). Without the write: "postcondition not
          satisfied" on `*r@.value() == dev_result(old(self).pending())`. Without clearing busy:
          the same on `final(self).wf()` and on `!final(self).busy()`. `dev_result(x)` in exec
          code: "cannot call function `…::dev_result` with mode spec" (and `*p.value()` in exec
          code: the same for `value`). `let Tracked(o) = self.held;`: E0507 "cannot move out of
          `self.held` which is behind a mutable reference"; its help line ("consider borrowing
          here": `&self.held`) is E0507 again, "cannot move out of a shared reference".
          `self.held@.tracked_take()`: "cannot take mutable borrow of ghost-mode place".
          `self.held.borrow_mut().tracked_unwrap()`: E0507 "cannot move out of a mutable
          reference" (tracked_unwrap wants the Option by value).
        */
        // BEGIN SPEC
        pub fn complete(&mut self, c: &PCell<u64>) -> (r: Tracked<PointsTo<u64>>)
            requires
                old(self).wf(),
                old(self).busy(),
                c.id() == old(self).buf(),
            ensures
                final(self).wf(),
                !final(self).busy(),
                final(self).buf() == old(self).buf(),
                r@.id() == c.id(),
                *r@.value() == dev_result(old(self).pending()),
        // END SPEC
        {
            let tracked mut p = self.held.borrow_mut().tracked_take();
            let x = c.read(Tracked(&p));
            c.write(Tracked(&mut p), x / 2);  // WHY: dev_result is spec-only; exec code computes its body
            self.busy = false;
            Tracked(p)
        }
// BEGIN SPEC
    }
} // mod dma

use dma::{Dma, dev_result};
// END SPEC

/* SKELETON · run_again
  run_again is outside module dma: d.held is private here, and wf(), busy(), buf() and pending()
  are closed. The device owns the buffer (busy), so run_again holds no permission and has nothing
  to read c with until complete hands one back. About d after each call, only that call's
  ensures are known, among them that buf() is unchanged (R5).
  1. Call d.complete(c) and unpack the result with a `Tracked(p)` pattern (R5).                   R5
  2. Read the result out of the cell through p (R4), before step 3.                               R4
  3. Hand p back with d.submit(Tracked(p)) (R5). Its requires p.id() == buf() come from
     complete's ensures (r's id, buf() unchanged).                                                R5
  4. Return the value read.
  Checkpoints (measured on the solution). Without step 3: "postcondition not satisfied" on
  `final(d).busy()` and on `final(d).pending() == r`. Reading after step 3: E0382 "borrow of
  moved value: `p`" (the device owns the buffer again). `let p = d.complete(c);`: E0308
  "mismatched types" at `d.submit(Tracked(p))` (p is already a Tracked: unpack it with the
  pattern). Reaching into d (`d.held.borrow()`): E0616 "field `held` of struct `dma::Dma` is
  private". A second complete/submit round: "postcondition not satisfied" on
  `r == dev_result(old(d).pending())` (the device halves the value again).
*/
// BEGIN SPEC
fn run_again(d: &mut Dma, c: &PCell<u64>) -> (r: u64)
    requires
        old(d).wf(),
        old(d).busy(),
        c.id() == old(d).buf(),
    ensures
        final(d).wf(),
        final(d).busy(),
        final(d).buf() == old(d).buf(),
        r == dev_result(old(d).pending()),
        final(d).pending() == r,
// END SPEC
{
    let Tracked(p) = d.complete(c);
    let r = c.read(Tracked(&p));  // WHY: before submit, which moves p to the device
    d.submit(Tracked(p));
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. No code can make a permission for buf, and outside module dma none can reach held, so the one
    permission has to travel: submit moves p into held (R2), complete takes it out (R3) and does
    the device's work through it (R4), and run_again carries it from complete back to submit (R5).
H2. submit: pending (R1), then held and busy (R2). complete: take the permission out of
    self.held.borrow_mut() (R3), read the cell, write x / 2 (R4), clear busy, return it.
    W1 moves a permission out of one Option field and into another the same way. run_again:
    complete, read, submit, in that order (R5, R4).
H3. submit:    self.pending = Ghost(*p.value());  self.held = Tracked(Some(p));
    complete:  let tracked mut p = self.held.borrow_mut().tracked_take();
               then c.write(Tracked(&mut p), x / 2) after reading x
    run_again: let Tracked(p) = d.complete(c);
*/
