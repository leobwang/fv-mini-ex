// H044 | Zero-copy buffer handoff through submission and completion queues | 40-75 min | tracked Seq aligned with an exec Vec, tracked Map stage, tracked_pop_front, PointsTo::is_exclusive, recursive proof fn over tracked collections, ghost bookkeeping Map, learner-written wf
// GOAL
//   io_uring (Linux's asynchronous I/O interface) lets an application hand buffers to a device
//   without copying them: it posts requests on a submission queue (SQ); the device takes them,
//   works on the buffers by itself, and posts the finished ones on a completion queue (CQ).
//   Modeled subset: one SQ and one CQ whose entries are buffer indices, run sequentially (no
//   timing, no interrupts; the device's two steps are ordinary calls). Buffer i is the cell
//   bufs[i]: PCell<u64> (vstd::cell::pcell: it always holds a value). Touching it needs its
//   permission, a tracked p: PointsTo<u64> with p.id() == bufs[i].id(), whose contents are
//   *p.value(). Whoever holds the permission owns the buffer; nothing is ever copied. A Ring
//   holds the permissions of the buffers in flight (submitted, not yet reaped): sq_perms for the
//   SQ entries (in sq's order), dev for the buffers the device is working on (keyed by index),
//   cq_perms for the CQ entries (in cq's order). The ghost map submitted records each submitted
//   buffer's input value; the device turns input x into dev_result(x) = x % 251. submit hands
//   buffer i and its permission to the ring; its only evidence that i is not already in flight
//   is the permission itself. device_fetch moves the SQ head to the device; device_complete does
//   the work on buffer i and posts i on the CQ; reap hands back the CQ head's index and
//   permission, holding dev_result of its input. Each ensures pins sq_perms, dev and cq_perms
//   exactly (which permission moved where), so only device_complete may change a buffer: its
//   ensures says the permission it posts holds dev_result of what dev held (s.last() is a Seq's
//   last entry). You write the invariant wf(): new (given) ensures it and every other ensures is
//   frozen, so it must be a real invariant. old(self) and final(self) are self at the start and
//   at the return.
//
// GUIDE
//   Entries R1–R7 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   wf and the four functions below have a SKELETON each: the order in which those entries are used.

use vstd::prelude::*;
use vstd::cell::pcell::{PCell, PointsTo};

verus! {

// BEGIN SPEC
spec fn dev_result(x: u64) -> u64 {
    x % 251
}

struct Ring {
    bufs: Vec<PCell<u64>>,
    sq: Vec<usize>,
    cq: Vec<usize>,
    sq_perms: Tracked<Seq<PointsTo<u64>>>,
    dev: Tracked<Map<nat, PointsTo<u64>>>,
    cq_perms: Tracked<Seq<PointsTo<u64>>>,
    submitted: Ghost<Map<nat, u64>>,
}
// END SPEC

impl Ring {
    /* SKELETON · wf
      The invariant every function requires and gives back. new (below, given) must establish it
      on empty queues, and reap's frozen ensures must follow from it, so it says, stage by stage,
      where each in-flight buffer's permission sits and what it holds. One `&&&` conjunct (or one
      `forall`) per role; the formulas are yours:
        the SQ lines up       sq_perms has as many entries as sq                            R1, R2
        each SQ entry k       sq[k] is a buffer index; sq_perms[k] is for that buffer's cell
                              and holds the input recorded in submitted for it               R1, W1
        the CQ lines up       the same for cq and cq_perms, except that the contents are
                              the device's result of the input                              R1, W1
        each device key j     a buffer index (device_complete reads bufs[j] in exec code,
                              and lemma_absent_map stops at bufs.len()); dev[j] is for
                              bufs[j]'s cell (read and write need that) and holds the input
      You need no "an index appears only once" clause: submit and reap get that from the
      permissions themselves (R3, W2; the two milestones). submit could not do without them in
      any case: nothing else says that buffer i is not already in flight. Nor do you need a
      `submitted@.dom().contains(..)` clause: R7's facts about the other keys need only that
      the key differs.
      Checkpoints (measured with the solution's functions). Without the device-key bound:
      "precondition not satisfied" at `self.bufs[i]` in device_complete, twice (read and
      write). Without the CQ contents clause: "postcondition not satisfied" on reap's
      `*r.1@.value() == dev_result(..)`. Without the SQ length clause: "postcondition not
      satisfied" on `final(self).wf()` in submit, device_fetch and reap, and "precondition not
      satisfied" at tracked_pop_front in device_fetch. Without the device-key id clause:
      "precondition not satisfied" at `.read(..)` and `.write(..)` in device_complete (into
      cell/pcell.rs: the permission is not known to be for that cell), and "postcondition not
      satisfied" on `final(self).wf()` in submit and reap (✘ on the dev contents clause). With
      the stub's `true`: "precondition not satisfied" at both tracked_pop_front calls and twice
      at device_complete's read (into std_specs/vec.rs for `self.bufs[i]`, into cell/pcell.rs
      for the id link), and "postcondition not satisfied" on reap's `r.0 < old(self).bufs.len()`.
    */
    // BEGIN SPEC
    spec fn wf(&self) -> bool
    // END SPEC
    {
        &&& self.sq_perms@.len() == self.sq@.len()
        &&& self.cq_perms@.len() == self.cq@.len()
        &&& forall|k: int| 0 <= k < self.sq@.len() ==> {
            &&& #[trigger] self.sq@[k] < self.bufs@.len()
            &&& self.sq_perms@[k].id() == self.bufs@[self.sq@[k] as int].id()
            &&& *self.sq_perms@[k].value() == self.submitted@[self.sq@[k] as nat]
        }
        &&& forall|k: int| 0 <= k < self.cq@.len() ==> {
            &&& #[trigger] self.cq@[k] < self.bufs@.len()
            &&& self.cq_perms@[k].id() == self.bufs@[self.cq@[k] as int].id()
            &&& *self.cq_perms@[k].value() == dev_result(self.submitted@[self.cq@[k] as nat])
        }
        &&& forall|j: nat| #[trigger] self.dev@.dom().contains(j) ==> {
            &&& j < self.bufs@.len()
            &&& self.dev@[j].id() == self.bufs@[j as int].id()
            &&& *self.dev@[j].value() == self.submitted@[j]
        }
    }

    // BEGIN SPEC
    fn new(bufs: Vec<PCell<u64>>) -> (r: Ring)
        ensures
            r.wf(),
            r.bufs@ == bufs@,
            r.sq@ == Seq::<usize>::empty(),
            r.cq@ == Seq::<usize>::empty(),
            r.dev@.dom() == Set::<nat>::empty(),
            r.submitted@ == Map::<nat, u64>::empty(),
    {
        Ring {
            bufs,
            sq: Vec::new(),
            cq: Vec::new(),
            sq_perms: Tracked(Seq::tracked_empty()),
            dev: Tracked(Map::tracked_empty()),
            cq_perms: Tracked(Seq::tracked_empty()),
            submitted: Ghost(Map::empty()),
        }
    }
    // END SPEC

    /* SKELETON · submit
      The Ring is behind &mut self; p is owned here (by value). Before p goes into the ring, use
      it: holding p proves that no permission in the ring is for bufs[i]'s cell (R3), so by wf
      the index i is not in sq, not in cq and not a dev key (W2), and recording i in submitted
      changes no entry wf talks about (R7).
      1. Rebind p as a `let tracked mut` local: the milestones borrow it as &mut (R3).          R3
      2. One proof block, three milestone calls with that local: lemma_absent_seq on sq_perms
         and on cq_perms (n: the Seq's length, `self.sq_perms@.len() as int` and the same for
         cq_perms), lemma_absent_map on dev (n: `self.bufs@.len()`). Lend each tracked field
         with .borrow(), as in W2.                                                               W2
      3. Push i onto sq, record the input in submitted (a Ghost(..) of a spec expression about
         the local), and push the permission onto sq_perms (R1). Step 3 must come after step 2:
         the push moves the permission into the ring.                                       R1, R7
      Checkpoints (measured on the solution). Without the lemma_absent_map call: "postcondition
      not satisfied" on `final(self).wf()`, the ✘ on wf's dev contents clause (one sq_perms
      call missing: on the SQ contents clause; the cq_perms call: on the CQ one). Without the
      tracked push: the same, the ✘ on wf's SQ length clause, and "postcondition not satisfied"
      on `final(self).sq_perms@ == old(self).sq_perms@.push(p)`. Calls after the push: E0382
      "borrow of moved value". `&mut p` on the parameter itself: E0596 "cannot
      borrow `p` as mutable", and rustc's help `Tracked(mut p)` is "ill-formed
      unwrap_parameter header". `&self.sq_perms@` as the Seq argument: "expression has mode
      spec, expected mode proof" (@ is a spec copy). `let tracked Tracked(s) = self.sq_perms;`:
      E0507 "cannot move out of `self.sq_perms` which is behind a mutable reference"; its help
      `&self.sq_perms` makes s a Seq, not a reference (E0308 "mismatched types" at the call), and
      that help's `&s` is E0507 "cannot move out of a shared reference". The calls outside a
      proof block: "The Verus types 'nat' and 'int' can only be used in ghost code".
    */
    // BEGIN SPEC
    fn submit(&mut self, i: usize, Tracked(p): Tracked<PointsTo<u64>>)
        requires
            old(self).wf(),
            i < old(self).bufs.len(),
            p.id() == old(self).bufs[i as int].id(),
        ensures
            final(self).wf(),
            final(self).bufs@ == old(self).bufs@,
            final(self).sq@ == old(self).sq@.push(i),
            final(self).cq@ == old(self).cq@,
            final(self).sq_perms@ == old(self).sq_perms@.push(p),
            final(self).dev@ == old(self).dev@,
            final(self).cq_perms@ == old(self).cq_perms@,
            final(self).submitted@ == old(self).submitted@.insert(i as nat, *p.value()),
    // END SPEC
    {
        let tracked mut q = p;
        proof {  // WHY: before the push below, which moves q into the ring
            lemma_absent_seq(&mut q, self.sq_perms.borrow(), self.sq_perms@.len() as int);
            lemma_absent_seq(&mut q, self.cq_perms.borrow(), self.cq_perms@.len() as int);
            lemma_absent_map(&mut q, self.dev.borrow(), self.bufs@.len());
        }
        self.sq.push(i);
        self.submitted = Ghost(self.submitted@.insert(i as nat, *q.value()));
        proof {
            self.sq_perms.borrow_mut().tracked_push(q);
        }
    }

    /* SKELETON · device_fetch
      The device takes the SQ head. No permission is created or dropped: the head's permission
      moves from sq_perms to dev.
      1. Remove sq's head in exec code (R2).                                                    R2
      2. In a proof block, pop sq_perms' head (R2) and insert it into dev under the index
         (E097's tracked_insert; `i as nat`).                                                    R2
      3. Return the index. remove(0) on the Vec gives drop_first by itself; wf's SQ clauses
         hold for the shifted lists by themselves (R2).
      Checkpoints (measured on the solution). Without step 2: "postcondition not satisfied" on
      `final(self).wf()` (✘ on wf's SQ length clause) and on `final(self).sq_perms@ ==
      old(self).sq_perms@.drop_first()`. `self.sq_perms@.tracked_pop_front()`: "cannot take
      mutable borrow of ghost-mode place".
    */
    // BEGIN SPEC
    fn device_fetch(&mut self) -> (i: usize)
        requires
            old(self).wf(),
            old(self).sq.len() > 0,
        ensures
            final(self).wf(),
            i == old(self).sq[0],
            final(self).bufs@ == old(self).bufs@,
            final(self).sq@ == old(self).sq@.drop_first(),
            final(self).cq@ == old(self).cq@,
            final(self).sq_perms@ == old(self).sq_perms@.drop_first(),
            final(self).dev@ == old(self).dev@.insert(i as nat, old(self).sq_perms@[0]),
            final(self).cq_perms@ == old(self).cq_perms@,
            final(self).submitted@ == old(self).submitted@,
    // END SPEC
    {
        let i = self.sq.remove(0);
        proof {
            let tracked p = self.sq_perms.borrow_mut().tracked_pop_front();
            self.dev.borrow_mut().tracked_insert(i as nat, p);
        }
        i
    }

    /* SKELETON · device_complete
      The device finishes buffer i: it owns i's permission (in dev), so it may write the cell.
      1. Take i's permission out of dev into a `let tracked mut` local q (E097's tracked_remove;
         the requires says dev holds i).
      2. Do the device's work through it: read bufs[i], lending the local as `Tracked(&q)`,
         then write back the result, lending it as `Tracked(&mut q)` (M089's R4: dev_result is
         spec only, so compute x % 251). bufs[i] needs i < bufs.len() and the read and write
         need the permission's id link: wf's device-key clauses.
      3. Push i onto cq and the permission onto cq_perms (R1).                                  R1
      Checkpoints (measured on the solution). Without the write: "postcondition not satisfied"
      on `final(self).wf()` (✘ on wf's CQ contents clause) and on `*final(self).cq_perms@.last()
      .value() == dev_result(..)`. Without the tracked push: "postcondition not satisfied" on
      `final(self).wf()` (✘ on wf's CQ length clause) and on `final(self).cq_perms@ ==
      old(self).cq_perms@.push(..)`. `Tracked(q)` (the owned local, as if it were E098's
      reference) in read: E0308 "mismatched types", expected `&PointsTo<u64>`, found
      `PointsTo<u64>`, and rustc's help "consider borrowing here" `&q` is the fix; in write the
      same with `&mut PointsTo<u64>` and "consider mutably borrowing here" `&mut q`.
    */
    // BEGIN SPEC
    fn device_complete(&mut self, i: usize)
        requires
            old(self).wf(),
            old(self).dev@.dom().contains(i as nat),
        ensures
            final(self).wf(),
            final(self).bufs@ == old(self).bufs@,
            final(self).sq@ == old(self).sq@,
            final(self).cq@ == old(self).cq@.push(i),
            final(self).sq_perms@ == old(self).sq_perms@,
            final(self).dev@ == old(self).dev@.remove(i as nat),
            final(self).cq_perms@ == old(self).cq_perms@.push(final(self).cq_perms@.last()),
            final(self).cq_perms@.last().id() == old(self).dev@[i as nat].id(),
            *final(self).cq_perms@.last().value() == dev_result(*old(self).dev@[i as nat].value()),
            final(self).submitted@ == old(self).submitted@,
    // END SPEC
    {
        let tracked mut p = self.dev.borrow_mut().tracked_remove(i as nat);
        let x = self.bufs[i].read(Tracked(&p));
        self.bufs[i].write(Tracked(&mut p), x % 251);  // WHY: dev_result is spec-only
        self.cq.push(i);
        proof {
            self.cq_perms.borrow_mut().tracked_push(p);
        }
    }

    /* SKELETON · reap
      The application takes the CQ head back. Removing its index from submitted must not
      disturb any other in-flight entry: that needs the index to be nowhere else in the ring,
      which the popped permission proves, exactly as in submit.
      1. Remove cq's head in exec code, and pop cq_perms' head into a `let tracked mut` local
         (R2).                                                                                   R2
      2. One proof block, the three milestone calls with that local, on what is left: sq_perms,
         cq_perms (already without the head) and dev, with the same n arguments as in submit
         (W2).                                                                                   W2
      3. Remove the index from submitted (R7), and return the index with Tracked(..) of the
         local.                                                                                  R7
      Checkpoints (measured on the solution). Without the cq_perms call of step 2:
      "postcondition not satisfied" on `final(self).wf()`, the ✘ on wf's CQ contents clause
      (sq_perms call: the SQ contents clause; dev call: the dev contents clause). The popped
      permission's id and value are known from wf before any call: reap's other ensures hold
      without step 2.
    */
    // BEGIN SPEC
    fn reap(&mut self) -> (r: (usize, Tracked<PointsTo<u64>>))
        requires
            old(self).wf(),
            old(self).cq.len() > 0,
        ensures
            final(self).wf(),
            r.0 == old(self).cq[0],
            r.0 < old(self).bufs.len(),
            r.1@.id() == old(self).bufs[r.0 as int].id(),
            *r.1@.value() == dev_result(old(self).submitted@[r.0 as nat]),
            r.1@ == old(self).cq_perms@[0],
            final(self).bufs@ == old(self).bufs@,
            final(self).sq@ == old(self).sq@,
            final(self).cq@ == old(self).cq@.drop_first(),
            final(self).sq_perms@ == old(self).sq_perms@,
            final(self).dev@ == old(self).dev@,
            final(self).cq_perms@ == old(self).cq_perms@.drop_first(),
            final(self).submitted@ == old(self).submitted@.remove(r.0 as nat),
    // END SPEC
    {
        let i = self.cq.remove(0);
        let tracked mut p = self.cq_perms.borrow_mut().tracked_pop_front();
        proof {
            lemma_absent_seq(&mut p, self.sq_perms.borrow(), self.sq_perms@.len() as int);
            lemma_absent_seq(&mut p, self.cq_perms.borrow(), self.cq_perms@.len() as int);
            lemma_absent_map(&mut p, self.dev.borrow(), self.bufs@.len());
        }
        self.submitted = Ghost(self.submitted@.remove(i as nat));
        (i, Tracked(p))
    }
}

// MILESTONE (optional: change or delete)
// A permission p you hold is for another cell than s[k], for every k < n. Recursion on n,
// counting down (the guide's R6 counts up): when n > 0, the recursive call for n - 1 (R6) and
// one is_exclusive at index n - 1 (R3, R4). The first ensures says p comes back unchanged, so
// callers keep its id and value.
proof fn lemma_absent_seq(tracked p: &mut PointsTo<u64>, tracked s: &Seq<PointsTo<u64>>, n: int)
    requires
        0 <= n <= s.len(),
    ensures
        *final(p) == *old(p),
        forall|k: int| 0 <= k < n ==> (#[trigger] s[k]).id() != final(p).id(),
    decreases n,
{
    if n > 0 {
        lemma_absent_seq(p, s, n - 1);
        p.is_exclusive(s.tracked_borrow(n - 1));
    }
}

// MILESTONE (optional: change or delete)
// The same for the values of a tracked map at keys below n; the key n - 1 is `(n - 1) as nat`.
// A key need not be present: borrow only under an `if` (R5). Without it: "precondition not
// satisfied" at tracked_borrow.
proof fn lemma_absent_map(tracked p: &mut PointsTo<u64>, tracked m: &Map<nat, PointsTo<u64>>, n: nat)
    ensures
        *final(p) == *old(p),
        forall|j: nat| j < n && #[trigger] m.dom().contains(j) ==> m[j].id() != final(p).id(),
    decreases n,
{
    if n > 0 {
        lemma_absent_map(p, m, (n - 1) as nat);
        if m.dom().contains((n - 1) as nat) {
            p.is_exclusive(m.tracked_borrow((n - 1) as nat));
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two permissions held at once are for different cells (R3). The permission submit receives,
    and the one reap pops, are held next to every permission in the ring, so (with wf linking
    each stored permission to its index) their index is in flight nowhere else (W2): inserting
    it into submitted, or removing it, leaves every other entry's recorded input alone (R7).
    The rest is moving one permission per call between containers, in step with the exec Vecs
    (R1, R2, W1).
H2. wf: two length equalities; a forall over sq indices (index < bufs.len(), id, contents ==
    submitted[sq[k]]), the same over cq with dev_result, and a forall over dev's keys (key <
    bufs.len(), id, contents == submitted[key]). Milestones: recursion on n with is_exclusive
    on s[n - 1] (map: only when key n - 1 is present). submit and reap: rebind or pop into a
    `let tracked mut` local, then call lemma_absent_seq(&mut q, self.sq_perms.borrow(), len),
    the same for cq_perms, and lemma_absent_map(&mut q, self.dev.borrow(), self.bufs@.len()),
    all in one proof block, before the permission moves.
H3. wf:   forall|k: int| 0 <= k < self.sq@.len() ==> {
              &&& #[trigger] self.sq@[k] < self.bufs@.len()
              &&& self.sq_perms@[k].id() == self.bufs@[self.sq@[k] as int].id()
              &&& *self.sq_perms@[k].value() == self.submitted@[self.sq@[k] as nat] }
    lemma_absent_seq: if n > 0 { lemma_absent_seq(p, s, n - 1); p.is_exclusive(s.tracked_borrow(n - 1)); }
    reap:             let i = self.cq.remove(0);
                      let tracked mut p = self.cq_perms.borrow_mut().tracked_pop_front();
                      proof { …three calls… }  …the submitted remove…
*/
