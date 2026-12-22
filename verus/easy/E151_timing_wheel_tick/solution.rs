// E151 | Calendar queue: tick pops exactly the due events | 2-3 min | bucketed event queue, Vec<Vec<Ev>>, push through a nested index, std::mem::swap to take a slot, const modulus, wf predicate
// GOAL
//   A discrete-event simulator keeps its pending events in the bucket array of a calendar queue
//   (Brown 1988), so that a clock tick looks at one bucket and not at every event. Time is an
//   integer step counter. An event Ev { t, id } is due at time t. The Wheel has W = 64 slots, and
//   now is the step about to run. An event waits in slot t % W. wf(), the invariant both methods
//   keep, says so, and says that every pending event is due in the window now <= t < now + W.
//   That window is one lap of the wheel, so slot now % W holds the events due at now and no others.
//   schedule(e): append e to its slot; the clock and the other slots do not change.
//   tick(): return the events due at the old now, in scheduling order, leave their slot empty,
//   and advance the clock by one. The other slots do not change, so no event is lost, and wf()
//   at the new time says that no event is late.
//   Named subset: an event a full lap or more ahead is rejected by schedule's `requires`. There
//   is no overflow list, and Brown's resizing of the bucket array is left out.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
const W: u64 = 64;

#[derive(Clone, Copy)]
struct Ev {
    t: u64,
    id: u32,
}

struct Wheel {
    slots: Vec<Vec<Ev>>,
    now: u64,
}
// END SPEC

impl Wheel {
// BEGIN SPEC
    spec fn wf(&self) -> bool {
        &&& self.slots.len() == W
        &&& self.now < u64::MAX - W
        &&& forall|s: int, j: int| 0 <= s < W && 0 <= j < self.slots[s].len() ==> {
            &&& (#[trigger] self.slots[s][j]).t % W == s
            &&& self.now <= self.slots[s][j].t < self.now + W
        }
    }
// END SPEC

    /* SKELETON · schedule
      1. Compute the index of e's slot from e.t, as a usize.                                  R1
      2. Push e into that slot, in place: one line that indexes self.slots and pushes.        R2
      No assert is needed: Verus unfolds wf() by itself and re-checks it when the fn returns.
      Checkpoints (try them on a copy with tools/check-file <copy>). Without step 2 (the stub):
      "postcondition not satisfied" on the last ensures, the one about the slots. With e.t itself
      as the index: "precondition not satisfied" on the indexed slot, and "postcondition not
      satisfied" on final(self).wf() and on the last ensures.
    */
// BEGIN SPEC
    fn schedule(&mut self, e: Ev)
        requires
            old(self).wf(),
            old(self).now <= e.t < old(self).now + W,
        ensures
            final(self).wf(),
            final(self).now == old(self).now,
            forall|s: int| 0 <= s < W ==> #[trigger] final(self).slots[s]@
                == if s == e.t % W { old(self).slots[s]@.push(e) } else { old(self).slots[s]@ },
// END SPEC
    {
        let s = (e.t % W) as usize;
        self.slots[s].push(e);
    }

    /* SKELETON · tick
      1. Compute the index of the slot that is due, from self.now before the clock moves.      R1
      2. Take that slot's Vec out and leave an empty one in its place: start from an empty
         local Vec and swap the two.                                                          R3
      3. Advance the clock by one and return the local Vec.
      No assert is needed: Verus gets "all of them are due now" and "the rest is due later" from
      wf() and the one-lap window.                                                            R4
      Checkpoints (try them on a copy with tools/check-file <copy>). Each gives "postcondition
      not satisfied". Without step 2's swap: on final(self).wf() (the due events are still there,
      and late at the new time) and on the ensures about due@. A clone of the slot instead of the
      swap: on final(self).wf() and on the last ensures. Without the advance in step 3: on
      final(self).now == old(self).now + 1. The slot of now + 1 instead of now: on
      final(self).wf() and on the ensures about due@.
    */
// BEGIN SPEC
    fn tick(&mut self) -> (due: Vec<Ev>)
        requires
            old(self).wf(),
            old(self).now + 1 < u64::MAX - W,
        ensures
            final(self).wf(),
            final(self).now == old(self).now + 1,
            due@ == old(self).slots[(old(self).now % W) as int]@,
            forall|j: int| 0 <= j < due.len() ==> (#[trigger] due[j]).t == old(self).now,
            forall|s: int| 0 <= s < W ==> #[trigger] final(self).slots[s]@
                == if s == old(self).now % W { seq![] } else { old(self).slots[s]@ },
// END SPEC
    {
        let s = (self.now % W) as usize;
        let mut due: Vec<Ev> = Vec::new();
        // WHY: `let due = self.slots[s];` would move a Vec out of a Vec, which Rust forbids.
        std::mem::swap(&mut due, &mut self.slots[s]);
        self.now = self.now + 1;
        due
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both methods touch one slot only, and a time modulo W is its index (R1). schedule changes the
    slot in place (R2). tick needs the slot's Vec itself, and Rust does not let you move it out of
    self.slots by indexing (R3).
H2. schedule: cast e.t % W to usize, then push through the index (R1, R2). tick: the due slot is
    the one of the old now (R4). Swap an empty Vec with it (R3), then add one to self.now, then
    return the Vec that now holds the events.
H3. schedule: self.slots[s].push(e) with s the slot of e.t.
    tick: std::mem::swap(&mut due, &mut self.slots[s]) with s the slot of self.now, before
    self.now changes.
*/
