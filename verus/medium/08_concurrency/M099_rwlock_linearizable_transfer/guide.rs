/* Guide for M099 (Linearizable transfer under one big lock).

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
  - From a terminal: `tools/check-file verus/medium/08_concurrency/M099_rwlock_linearizable_transfer/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M099` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (one counter, no accounts).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, u32,
spec fn, proof { } blocks), Seq (push, last), modules with closed spec fns, traits with spec fns,
E073 (GhostVarAuth/GhostVar: new, agree and update on bare halves), M086 (Tracked<T> in
parameters, results and patterns) and M092 (the authority in a Tracked field: .borrow() to read
it, .borrow_mut() to change it).
*/
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::rwlock::{RwLock, RwLockPredicate};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// RwLock<V, P> is a lock around a value of type V. P is a type with `spec fn inv(self, v: V)`,
// and the lock carries one ghost value of P, l.pred(): l.pred().inv(v) holds for every v that
// the lock stores.
//
// AtMost: for a lock around a bare u32. The stored number is at most `max`.
pub struct AtMost {
    pub max: int,
}

impl RwLockPredicate<u32> for AtMost {
    open spec fn inv(self, v: u32) -> bool {
        v <= self.max
    }
}

// trail: an append-only ghost list of ints, oldest first. It is a ghost variable whose value is
// the list, wrapped in a module that keeps the two halves private: TrailAuth is the authority,
// Trail the other half. Outside the module start, agree and append are the only operations, so a
// trail can grow but nothing in it can be changed or removed. t@ is the list, t.now() its last item.
pub mod trail {
    use vstd::prelude::*;
    use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
    use vstd::resource::Loc;

    pub tracked struct TrailAuth {
        g: GhostVarAuth<Seq<int>>,
    }

    pub tracked struct Trail {
        g: GhostVar<Seq<int>>,
    }

    impl Trail {
        pub closed spec fn id(&self) -> Loc { self.g.id() }
        pub closed spec fn view(self) -> Seq<int> { self.g@ }
        pub open spec fn now(self) -> int { self@.last() }
    }

    impl TrailAuth {
        pub closed spec fn id(&self) -> Loc { self.g.id() }
        pub closed spec fn view(self) -> Seq<int> { self.g@ }
        pub open spec fn now(self) -> int { self@.last() }

        pub proof fn start(x: int) -> (tracked r: (TrailAuth, Trail))
            ensures r.0.id() == r.1.id(), r.0@ == seq![x], r.1@ == seq![x],
        {
            let tracked (g, f) = GhostVarAuth::new(seq![x]);
            (TrailAuth { g: g }, Trail { g: f })
        }

        pub proof fn agree(tracked &self, tracked t: &Trail)
            requires self.id() == t.id(),
            ensures self@ == t@,
        {
            self.g.agree(&t.g);
        }

        pub proof fn append(tracked &mut self, tracked t: &mut Trail, x: int)
            requires old(self).id() == old(t).id(),
            ensures
                old(self).id() == final(self).id(), old(t).id() == final(t).id(),
                old(self)@ == old(t)@, final(self)@ == old(t)@.push(x), final(t)@ == old(t)@.push(x),
        {
            self.g.agree(&t.g);
            let ghost all = t@.push(x);
            self.g.update(&mut t.g, all);
        }
    }
}

use trail::{Trail, TrailAuth};

// Meter: a tick counter for a lock, with the authority half of a trail in the field tr. MeterInv
// says that the trail is the one with id `id`, that its last item is the exec number ticks, and
// that ticks is at most 1000. Whoever holds the other half, a Trail called f below, can say what
// the counter's value is now and what it has been.
pub struct Meter {
    pub ticks: u32,
    pub tr: Tracked<TrailAuth>,
}

pub struct MeterInv {
    pub id: Loc,
}

impl RwLockPredicate<Meter> for MeterInv {
    open spec fn inv(self, m: Meter) -> bool {
        &&& m.tr@.id() == self.id
        &&& m.tr@.now() == m.ticks
        &&& m.ticks <= 1000
    }
}

// ==== Part R ==================================================================================

// R1 · `RwLock::new(v, Ghost(p))` moves v into a new lock whose predicate value is p. It adds the
// GOAL p.inv(v), and then the CONTEXT has l.pred() == p. p is ghost: it may hold ints and ids,
// and it never changes afterwards.
fn r1_new(x: u32) -> (l: RwLock<u32, AtMost>)
    ensures
        l.pred().max == 100,
{
    let mut y = x;
    if y > 100 { y = 100; }  // ◀ R1
    RwLock::new(y, Ghost(AtMost { max: 100 }))
}

// R2 · `let (mut v, h) = l.acquire_write();` waits until nobody else holds the lock, then moves the
// stored value out to you, with a handle h. The CONTEXT gets l.pred().inv(v) and nothing else
// about v: any thread may have changed it since you last looked. `h.release_write(v);` puts a value
// back and gives up h. It adds the GOAL l.pred().inv(v) for the value you put back; in between, v
// is yours alone and inv may be false. (v + 1 cannot overflow: inv bounds v.)
fn r2_wrap(l: &RwLock<u32, AtMost>)
    requires
        l.pred().max == 100,
{
    let (mut v, h) = l.acquire_write();
    // ? assert(v <= 100);
    // ? let bad: u32 = v + 4_294_967_200;
    v = v + 1;
    // ? assert(v <= l.pred().max);
    if v > 100 { v = 0; }  // ◀ R2
    h.release_write(v);
    // ? let (w, h2) = l.acquire_write(); assert(w == v);
}

// R3 · `let h = l.acquire_read();` takes the lock for reading: other readers may hold it too, but
// no writer. `h.borrow()` gives a shared reference to the stored value, `h.release_read();` gives
// h back. The CONTEXT gets l.pred().inv(*h.borrow()). Copy what you need out of the reference
// before you release: a read taken after another acquire may see a different value.
fn r3_read_twice(l: &RwLock<u32, AtMost>) -> (r: (u32, u32))
    ensures
        r.0 == r.1,
        r.0 <= l.pred().max,
{
    let h = l.acquire_read();
    let v = h.borrow();
    let r = (*v, *v);
    // ? assert(*v <= l.pred().max);
    h.release_read();
    // ? let h = l.acquire_read(); let r = (r.0, *h.borrow()); h.release_read();
    r
}

// R4 · `proof { m.tr.borrow().agree(f); }` while the lock is held changes the CONTEXT: it adds
// m.tr@@ == f@. inv ties m.tr@.now() to the exec number m.ticks, so the caller's half f now
// says what the lock really stores. The call's requires (equal ids) comes from inv and the
// fn's requires together: both ids are l.pred().id.
fn r4_is_zero(l: &RwLock<Meter, MeterInv>, Tracked(f): Tracked<&Trail>) -> (z: bool)
    requires
        f.id() == l.pred().id,
    ensures
        z == (f.now() == 0),
{
    let h = l.acquire_read();
    let m = h.borrow();
    // ? assert(m.ticks == f.now());
    proof { m.tr.borrow().agree(f); }  // ◀ R4
    let z = m.ticks == 0;
    h.release_read();
    z
}

// R5 · `proof { m.tr.borrow_mut().append(f, x); }` between acquire_write and release_write: both
// halves get x as a new last item, while no other thread can see the stored value. The exec field
// must follow, because release_write has the GOAL inv(m), and inv compares the two. The first
// probe shows the ✔/✘ tree of inv at the point where only the trail has changed. Nothing removes
// an item, so `final(f)@ == old(f)@.push(0)` allows exactly one append in the whole call: the
// moment of that append is where the call takes effect (its linearization point). The second probe
// appends twice.
fn r5_reset(l: &RwLock<Meter, MeterInv>, Tracked(f): Tracked<&mut Trail>)
    requires
        old(f).id() == l.pred().id,
    ensures
        final(f).id() == old(f).id(),
        final(f)@ == old(f)@.push(0),
{
    let (mut m, h) = l.acquire_write();
    proof { m.tr.borrow_mut().append(f, 0); }  // ◀ R5
    // ? assert(l.pred().inv(m));
    m.ticks = 0;  // ◀ R5
    // ? proof { m.tr.borrow_mut().append(f, 0); }
    h.release_write(m);
}

// ==== Part W ==================================================================================

// W1 · R1 + a fresh trail: make a lock and the caller's half together. The authority goes into the
// lock, and the id that both halves share goes into the lock's predicate value, so a later call can
// check that a half belongs to this lock. The predicate value is ghost, so it may still mention
// tr.id() after tr has moved into the Meter.
fn w1_new_meter() -> (r: (RwLock<Meter, MeterInv>, Tracked<Trail>))
    ensures
        r.0.pred().id == r.1@.id(),
        r.1@@ == seq![7int],
{
    let tracked (tr, f) = TrailAuth::start(7);
    // ? let tracked (_, f) = TrailAuth::start(7);
    // ? let tracked (tr, _) = TrailAuth::start(8);
    let m = Meter { ticks: 7, tr: Tracked(tr) };
    (RwLock::new(m, Ghost(MeterInv { id: tr.id() })), Tracked(f))
}

// W2 · R2 + R5: empty the counter and return what it held. The result is about old(f).now(), the
// value before the call, and append's ensures supply it: the halves agreed before the append. On a
// path without an append nothing says so, and R4's agree is needed.
fn w2_drain(l: &RwLock<Meter, MeterInv>, Tracked(f): Tracked<&mut Trail>) -> (r: u32)
    requires
        old(f).id() == l.pred().id,
    ensures
        final(f).id() == old(f).id(),
        final(f)@ == old(f)@.push(0),
        r == old(f).now(),
{
    let (mut m, h) = l.acquire_write();
    let r = m.ticks;
    // ? assert(r == f.now());
    proof { m.tr.borrow_mut().append(f, 0); }  // ◀ W2
    // ? assert(r == old(f).now());
    m.ticks = 0;  // ◀ W2
    h.release_write(m);
    r
}

} // verus!
