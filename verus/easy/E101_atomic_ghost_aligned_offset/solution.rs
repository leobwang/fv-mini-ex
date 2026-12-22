// E101 | Aligned bump offset | 2-3 min | atomic_with_ghost! (load), struct_with_invariants! (predicate, ghost dependency), Ghost<int>
// GOAL
//   A bump allocator hands out memory by moving one shared atomic offset off forward, always by a
//   multiple of 8. So off changes all the time, but its remainder mod 8, the ghost value phase,
//   never does. Bump's wf() says: 0 <= phase < 8, and the value v in off has (v - phase) % 8 == 0.
//   Implement current_phase: return phase. It is ghost, so compiled code cannot read it; compute it
//   from one atomic load of off. (atomic_with_ghost! ops: load, store, swap, fetch_add, ...)
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::atomic_ghost::{AtomicU64, atomic_with_ghost};

verus! {

// The macro is called by its full path, so that no macro of the same name defined elsewhere in
// this file can replace it. new_bump is complete: it shows how a Bump is built.
// BEGIN SPEC
::vstd::prelude::struct_with_invariants!{
    pub struct Bump {
        pub off: AtomicU64<_, (), _>,
        pub phase: Ghost<int>,
    }

    pub open spec fn wf(&self) -> bool {
        predicate {
            0 <= self.phase@ < 8
        }

        invariant on off with (phase) is (v: u64, g: ()) {
            (v - phase@) % 8 == 0
        }
    }
}

fn new_bump(start: u64) -> (b: Bump)
    ensures
        b.wf(),
        b.phase@ == start as int % 8,
{
    let ghost p = start as int % 8;
    let off = AtomicU64::new(Ghost(Ghost(p)), start, Tracked(()));
    Bump { off, phase: Ghost(p) }
}
// END SPEC

/* SKELETON · current_phase
  1. One atomic_with_ghost! block around a load of b.off, with an empty ghost block. The value it
     returns, whatever other threads did before, satisfies the invariant.                      R1
  2. Compute phase from that value. The invariant says the two differ by a multiple of 8, and
     the predicate says 0 <= phase < 8, so only one number is possible.                    R2, W1
  Checkpoints, each "postcondition not satisfied" on `r == b.phase@`: with the plain method
  b.off.load() in step 1 (it promises nothing about the value), and without step 2 (returning the
  loaded value itself).
*/
// BEGIN SPEC
fn current_phase(b: &Bump) -> (r: u64)
    requires
        b.wf(),
    ensures
        r == b.phase@,
// END SPEC
{
    let v = atomic_with_ghost!(&b.off => load(); ghost g => { });
    v % 8
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The plain method b.off.load() promises nothing about the value. Load with the invariant opened
    (R1).
H2. Other threads may move off at any time, so the loaded value is not fixed, but a quantity
    computed from it can be (W1). Which one equals phase, given (v - phase) % 8 == 0 and
    0 <= phase < 8 (R2)?
H3. let v = atomic_with_ghost!(&b.off => load(); ghost g => { });
    then return the remainder of v mod 8.
*/
