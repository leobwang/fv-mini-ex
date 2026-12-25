/* Guide for E101 (Consistent snapshot under an RwLock).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E101_rwlock_consistent_snapshot/guide.rs` verifies
    the file as it stands; `tools/guide_sync.py -v verus E101` runs every experiment and prints
    what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no accounts, no total).
Assumed: Verus basics (fn, requires/ensures, u64, tuples, spec fn, a trait with a spec fn).
*/
use vstd::prelude::*;
use vstd::rwlock::{RwLock, RwLockPredicate};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A lock's type is RwLock<V, P>: V is the type of the stored value, P the type of its predicate.
// `impl RwLockPredicate<V> for P` says which values may be stored.

// Floor: every number stored in the lock is at least min. min is an int, so it is ghost.
pub struct Floor {
    pub min: int,
}

impl RwLockPredicate<u64> for Floor {
    open spec fn inv(self, x: u64) -> bool {
        x >= self.min
    }
}

// Ordered: every pair (lo, hi) stored in the lock has lo <= hi.
pub struct Ordered;

impl RwLockPredicate<(u64, u64)> for Ordered {
    open spec fn inv(self, p: (u64, u64)) -> bool {
        p.0 <= p.1
    }
}

// ==== Part R ==================================================================================

// R1 · `let h = l.acquire_read();` changes the CONTEXT: it waits for the lock and returns a read
// handle h. h@ is the value in the lock for as long as h exists, and the predicate holds for it:
// l.pred().inv(h@). That is all that is known about h@. h.rwlock() is the lock that h belongs to.
fn r1_acquire(l: &RwLock<u64, Floor>) {
    let h = l.acquire_read();
    // ? assert(h@ >= l.pred().min);
    // ? assert(h@ == l.pred().min);
    // ? assert(h.rwlock() == *l);
    h.release_read();
}

// R2 · `h.borrow()` changes the CONTEXT: it returns a reference to the stored value, and that
// value is h@. h@ itself is spec code, so exec code can get the value only this way. `*` copies
// it out. A number that does not come from the lock is not known to satisfy the predicate.
fn r2_borrow(l: &RwLock<u64, Floor>) -> (r: u64)
    ensures
        r >= l.pred().min,
{
    let h = l.acquire_read();
    let r = 0;
    let r = *h.borrow();  // ◀ R2
    // ? assert(r == h@);
    h.release_read();
    r
}

// R3 · `h.release_read();` gives the lock back and consumes h, so h cannot be used afterwards.
// It changes no fact: a copy made earlier keeps what is known about it. But the value in the lock
// may now change, so a second acquisition gives a handle that is not tied to the first one.
fn r3_release(l: &RwLock<u64, Floor>) {
    let h = l.acquire_read();
    let a = *h.borrow();
    h.release_read();
    // ? let late = *h.borrow();
    // ? assert(a >= l.pred().min);
    let g = l.acquire_read();
    let b = *g.borrow();
    g.release_read();
    // ? assert(b >= l.pred().min);
    // ? assert(a == b);
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: a fact that relates two parts of the stored value holds within ONE
// acquisition. p and q each satisfy lo <= hi, so p.1 - p.0 cannot underflow. Nothing relates a
// part of p to a part of q: a writer may have replaced the pair in between.
fn w1_width(l: &RwLock<(u64, u64), Ordered>) -> (w: u64) {
    let h = l.acquire_read();
    let p = *h.borrow();
    h.release_read();
    let g = l.acquire_read();
    let q = *g.borrow();
    g.release_read();
    // ? assert(q.0 <= q.1);
    // ? assert(p.0 <= q.1);
    // ? let mixed = q.1 - p.0;
    p.1 - p.0
}

} // verus!
