// E101 | Consistent snapshot under an RwLock | 1-3 min | vstd::rwlock::RwLock, RwLockPredicate, acquire_read, ReadHandle::borrow, release_read
// GOAL
//   Two account balances sit in one reader-writer lock l: many readers at a time, or one writer.
//   l.pred() is the lock's predicate, a ghost Accounts value fixed when the lock was made. Every
//   pair v stored in the lock satisfies l.pred().inv(v): v.0 + v.1 == total. Transfers by other
//   threads may change the pair at any moment when no reader holds the lock.
//   Implement snapshot: return both balances as they were at one moment. The first ensures says that
//   they add up to total. The second says that r is a pair the lock really held: some read handle h
//   of this lock (h.rwlock() == *l) shows r (h@ == r). Only l.acquire_read() makes such a handle.
//   Safety only: nothing is claimed about how long a thread waits for the lock.
//
// GUIDE
//   Entries R1–R3 and W1: one per construct, each an experiment (toggle its step or its probes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::rwlock::{ReadHandle, RwLock, RwLockPredicate};

verus! {

/* SKELETON · snapshot
  1. Take the lock for reading: this gives a handle h, and h@ satisfies the predicate.         R1
  2. Through h, copy the whole pair out of the lock, once.                                     R2
  3. Give the handle back, then return the copy. Verus finds the h of the exists by itself: it
     is the handle of step 1.                                                                  R3
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  With r.0 and r.1 read under two separate acquisitions: "postcondition not satisfied" on both
  ensures (W1). With the two numbers swapped: the same error, on the exists only.
  With step 3 before step 2: "borrow of moved value: `h`".
  Without the release in step 3 it still verifies: Verus does not check that a lock is released,
  but at run time the next writer would wait forever.
*/
// BEGIN SPEC
pub struct Accounts {
    pub total: int,
}

impl RwLockPredicate<(u64, u64)> for Accounts {
    open spec fn inv(self, v: (u64, u64)) -> bool {
        v.0 + v.1 == self.total
    }
}

fn snapshot(l: &RwLock<(u64, u64), Accounts>) -> (r: (u64, u64))
    ensures
        r.0 + r.1 == l.pred().total,
        exists|h: ReadHandle<(u64, u64), Accounts>| #[trigger] h.rwlock() == *l && h@ == r,
// END SPEC
{
    let h = l.acquire_read();
    let v = *h.borrow();
    h.release_read();
    v
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. total is ghost, so no computation can produce a right pair. It has to come from the lock (R1),
    and the exists asks for exactly the pair that a read handle showed.
H2. One acquisition gives one pair that satisfies the predicate (R1). Copy it through the handle
    (R2) before the release consumes the handle (R3). Two acquisitions may see two different
    pairs (W1).
H3. let h = l.acquire_read();  then copy with *h.borrow(), then h.release_read(), then the copy.
*/
