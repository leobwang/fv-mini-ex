/* Guide for H052 (Fine-grained bank: a concurrent audit sees the total).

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
  - Run one experiment at a time: an `assert` becomes a known fact for the lines after it, also when
    it fails. So a failing one can hide the errors below it.
  - From a terminal: `tools/check-file verus/hard/08_concurrency/H052_fine_grained_bank_audit/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H052` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (two copies of one setting, a room
with free seats; no accounts, no total).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, u32, spec fn,
proof fn, proof { } blocks), Tracked<T> in parameters, results and patterns (M086), E073 (GhostVarAuth
and GhostVar: new, agree, update), M099 (RwLock with a predicate, and an authority stored in the lock),
M101 (AtomicInvariant::new and open_atomic_invariant! on a content with several parts) and M102 (a rule
that several threads keep, each knowing only its own part).
*/
use vstd::prelude::*;
use vstd::invariant::{AtomicInvariant, InvariantPredicate, open_atomic_invariant};
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::rwlock::{RwLock, RwLockPredicate};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Num: what every lock in this guide stores. n is the number, gv the authority half of a ghost
// variable. The lock's predicate NumInv says that gv has the id `id` and the same value as n. So
// whoever holds the lock holds gv, and the other half says what n is.
pub struct Num {
    pub n: u32,
    pub gv: Tracked<GhostVarAuth<int>>,
}

pub struct NumInv {
    pub id: Loc,
}

impl RwLockPredicate<Num> for NumInv {
    open spec fn inv(self, v: Num) -> bool {
        v.gv@.id() == self.id && v.gv@@ == v.n
    }
}

// Twin: two copies of one setting, x and y, each behind its own lock. No lock's predicate can
// mention the other lock's number. So the other halves, p for x and q for y, live together in one
// AtomicInvariant (a shared ghost box), whose predicate can compare them: twin_ok(p@, q@). The
// box's constant is the pair of ids.
pub open spec fn twin_ok(x: int, y: int) -> bool {
    &&& x == y  // ◀ R6
    &&& x <= 1000  // ◀ R6
}

pub tracked struct TwinState {
    pub tracked p: GhostVar<int>,
    pub tracked q: GhostVar<int>,
}

pub struct TwinPred;

impl InvariantPredicate<(Loc, Loc), TwinState> for TwinPred {
    open spec fn inv(k: (Loc, Loc), st: TwinState) -> bool {
        &&& st.p.id() == k.0
        &&& st.q.id() == k.1
        &&& twin_ok(st.p@, st.q@)
    }
}

pub struct Twin {
    pub x: RwLock<Num, NumInv>,
    pub y: RwLock<Num, NumInv>,
    pub inv: Tracked<AtomicInvariant<(Loc, Loc), TwinState, TwinPred>>,
}

impl Twin {
    pub open spec fn ids(&self) -> (Loc, Loc) {
        self.inv@.constant()
    }

    pub open spec fn ok(&self) -> bool {
        self.x.pred().id == self.ids().0 && self.y.pred().id == self.ids().1
    }
}

// Room: one locked number, the free seats, and one reservation. claim is a second ghost variable:
// its authority is in the box, and its other half belongs to the caller who made the reservation.
// The box promises claim@ <= n@: at least that many seats are free. Its constant is the ids of n
// and of claim.
pub tracked struct RoomState {
    pub tracked n: GhostVar<int>,
    pub tracked claim: GhostVarAuth<int>,
}

pub struct RoomPred;

impl InvariantPredicate<(Loc, Loc), RoomState> for RoomPred {
    open spec fn inv(k: (Loc, Loc), st: RoomState) -> bool {
        &&& st.n.id() == k.0
        &&& st.claim.id() == k.1
        &&& st.claim@ <= st.n@
    }
}

pub struct Room {
    pub free: RwLock<Num, NumInv>,
    pub inv: Tracked<AtomicInvariant<(Loc, Loc), RoomState, RoomPred>>,
}

impl Room {
    pub open spec fn ids(&self) -> (Loc, Loc) {
        self.inv@.constant()
    }

    pub open spec fn ok(&self) -> bool {
        self.free.pred().id == self.ids().0
    }
}

// ==== Part R ==================================================================================

// R1 · `open_atomic_invariant!(t.inv.borrow() => st => { proof { … } });` with NO atomic operation in
// the block: the box may be opened just to learn something. The lock gives gv, the box gives the
// other half st.p, and agree in the block changes the CONTEXT: st.p@ is the exec number v.n. What
// the box promises about st.p@ is then a fact about v.n. It stays known after the block, because
// v.n cannot change while you hold the lock, and it can justify exec arithmetic there.
fn r1_double(t: &Twin) -> (d: u32)
    requires
        t.ok(),
    ensures
        d <= 2000,
{
    let h = t.x.acquire_read();
    let v = h.borrow();
    // ? assert(v.n <= 1000);
    open_atomic_invariant!(t.inv.borrow() => st => {
        proof { v.gv.borrow().agree(&st.p); }  // ◀ R1
    });
    let d = v.n + v.n;
    h.release_read();
    d
}

// R2 · two locks held AT THE SAME TIME, for a fact about both numbers. Each acquire gives only its
// own lock's predicate, so the CONTEXT says nothing that connects v and w. The box connects the two
// halves, and one agree per lock ties each half to its exec number. The second probe reads x again
// in a new critical section: the number read before says nothing about the new one.
fn r2_difference(t: &Twin) -> (d: u32)
    requires
        t.ok(),
    ensures
        d == 0,
{
    let hx = t.x.acquire_read();
    let hy = t.y.acquire_read();
    let v = hx.borrow();
    let w = hy.borrow();
    // ? assert(v.n == w.n);
    open_atomic_invariant!(t.inv.borrow() => st => {
        proof {
            v.gv.borrow().agree(&st.p);  // ◀ R2
            w.gv.borrow().agree(&st.q);  // ◀ R2
        }
    });
    let d = w.n - v.n;
    // ? let k = v.n; hx.release_read(); let hx = t.x.acquire_read(); let v = hx.borrow(); assert(k == v.n);
    hx.release_read();
    hy.release_read();
    d
}

// R3 · `a.gv.borrow_mut().update(&mut st.p, v as int);` in the block changes both halves of x's
// ghost variable: one half came from the lock, the other from the box. The box's predicate is the
// GOAL at the end of the block, and it speaks about p and q, so both change in one block: that needs
// both locks. The exec numbers follow after the block. No other thread sees them in between, since
// both locks are still held, and release_write has the GOAL that each number matches its gv.
// The assert at the end of the block repeats the block's goal, whose own error does not say which
// part fails. There is no ensures: once the locks are released, another thread may set other values.
fn r3_set(t: &Twin, v: u32)
    requires
        t.ok(),
        v <= 1000,
{
    let (mut a, ha) = t.x.acquire_write();
    let (mut b, hb) = t.y.acquire_write();
    open_atomic_invariant!(t.inv.borrow() => st => {
        proof {
            a.gv.borrow_mut().update(&mut st.p, v as int);  // ◀ R3
            // ? assert(TwinPred::inv(t.ids(), st));
            b.gv.borrow_mut().update(&mut st.q, v as int);  // ◀ R3
            assert(TwinPred::inv(t.inv@.constant(), st));
        }
    });
    a.n = v;  // ◀ R3
    b.n = v;
    ha.release_write(a);
    hb.release_write(b);
}

// R4 · a RESERVATION: a ghost number, claim, whose half you own and whose authority is in the box. Only
// you can change it, so claim@ stays what you know, however often other threads take the lock. The
// box's promise claim@ <= n@ turns that into a fact about the shared number: enough is there. So
// `v.n - n` needs no test at run time. You pay by lowering the claim in the same block; otherwise
// the promise would fail for the smaller number. (update also gives that the halves agreed
// before it, so no separate agree is needed on a path that updates.) To learn something about the
// claim without changing it, call agree. Its receiver is always the authority, here the box's
// st.claim, and a shared borrow of the caller's half is enough: the second probe.
fn r4_take(r: &Room, n: u32, Tracked(claim): Tracked<&mut GhostVar<int>>)
    requires
        r.ok(),
        old(claim).id() == r.ids().1,
        n <= old(claim)@,
    ensures
        final(claim).id() == old(claim).id(),
        final(claim)@ == old(claim)@ - n,
{
    let (mut v, h) = r.free.acquire_write();
    // ? assert(n <= v.n);
    open_atomic_invariant!(r.inv.borrow() => st => {
        proof {
            // ? st.claim.agree(claim); assert(n <= st.n@);
            st.claim.update(claim, claim@ - n);  // ◀ R4
            v.gv.borrow_mut().update(&mut st.n, v.n - n);  // ◀ R4
            assert(RoomPred::inv(r.inv@.constant(), st));
        }
    });
    // ? assert(v.n - n >= 0);
    v.n = v.n - n;
    h.release_write(v);
}

// R5 · the ghost step as a lemma: a proof fn that takes the box's content and the authorities as
// tracked `&mut`. Its requires has P::inv(k, *old(st)), and P::inv(k, *final(st)) is a GOAL in its
// ensures; the caller gets it as CONTEXT and closes the block with it. The caller knows about the
// changed things only what the ensures say: their new values, their ids, and any fact about the OLD
// values that it needs, here that the two were equal and at most 1000.
// r5_look is the read-only form: it only learns, so shared borrows `tracked st: &TwinState` and
// `tracked a: &GhostVarAuth<int>` are enough, and there is no old or final.
proof fn r5_set_both(
    k: (Loc, Loc),
    tracked st: &mut TwinState,
    tracked a: &mut GhostVarAuth<int>,
    tracked b: &mut GhostVarAuth<int>,
    v: int,
)
    requires
        TwinPred::inv(k, *old(st)),
        old(a).id() == k.0,
        old(b).id() == k.1,
        v <= 1000,
    ensures
        TwinPred::inv(k, *final(st)),
        final(a).id() == old(a).id(),
        final(b).id() == old(b).id(),
        final(a)@ == v,
        final(b)@ == v,
        old(a)@ == old(b)@,  // ◀ R5
        old(a)@ <= 1000,
{
    a.update(&mut st.p, v);  // ◀ R5
    b.update(&mut st.q, v);  // ◀ R5
    // ? assert(st.p.id() == k.0);
}

proof fn r5_look(
    k: (Loc, Loc),
    tracked st: &TwinState,
    tracked a: &GhostVarAuth<int>,
    tracked b: &GhostVarAuth<int>,
)
    requires
        TwinPred::inv(k, *st),
        a.id() == k.0,
        b.id() == k.1,
    ensures
        a@ == b@,
{
    a.agree(&st.p);  // ◀ R5
    b.agree(&st.q);  // ◀ R5
}

// R6 · choosing the box's rule (twin_ok, at the top of this file). Every conjunct is CONTEXT for each
// function that opens the box, and a GOAL for each block that changes the content. So collect what
// the functions need: r1_double needs x <= 1000, r2_difference needs x == y. Then check that every
// function that changes the content keeps the rule, and add what is missing for that. The two steps
// are in twin_ok. This proof fn shows what R1 and R2 get out of the rule; the errors in the other
// functions show who else relies on it.
proof fn r6_uses(x: int, y: int)
    requires
        twin_ok(x, y),
    ensures
        x + y <= 2000,
        y - x == 0,
{
}

// ==== Part W ==================================================================================

// W1 · make a Room: one GhostVarAuth::new per ghost number, and then every half goes to its place.
// The authority of n goes into the lock and its other half into the box; for claim it is the other
// way round, with the caller's half returned. All predicate values and constants name them by id.
fn w1_new_room(n: u32, Ghost(c): Ghost<int>) -> (r: (Room, Tracked<GhostVar<int>>))
    requires
        c <= n,
    ensures
        r.0.ok(),
        r.1@.id() == r.0.ids().1,
        r.1@@ == c,
{
    let tracked (xn, fn_) = GhostVarAuth::new(n as int);
    let tracked (xc, fc) = GhostVarAuth::new(c);
    let ghost k = (fn_.id(), fc.id());
    // ? let ghost k = (fc.id(), fn_.id());
    // ? let tracked (_, fc) = GhostVarAuth::new(c);
    let tracked st = RoomState { n: fn_, claim: xc };
    // ? assert(RoomPred::inv(k, st));
    let tracked inv = AtomicInvariant::new(k, st, 7);
    let free = RwLock::new(Num { n, gv: Tracked(xn) }, Ghost(NumInv { id: k.0 }));
    (Room { free, inv: Tracked(inv) }, Tracked(fc))
}

// W2 · R2 + R3 + R5: overwrite both copies and return the sum of the old ones, which is even. The
// block is a single call of the lemma. The sum is computed after the block, because only the lemma's
// ensures bound the old numbers and say that they are equal. It is computed before the two exec
// writes, which overwrite those numbers. The probe in the block calls the read-only lemma: the
// content goes in as `&st`, the authorities as `a.gv.borrow()`.
fn w2_replace(t: &Twin, v: u32) -> (s: u32)
    requires
        t.ok(),
        v <= 1000,
    ensures
        s % 2 == 0,
{
    let (mut a, ha) = t.x.acquire_write();
    let (mut b, hb) = t.y.acquire_write();
    // ? let early = a.n + b.n;
    open_atomic_invariant!(t.inv.borrow() => st => {
        proof {
            // ? r5_look(t.ids(), &st, a.gv.borrow(), b.gv.borrow()); assert(a.n == b.n);
            r5_set_both(t.ids(), &mut st, a.gv.borrow_mut(), b.gv.borrow_mut(), v as int);  // ◀ W2
        }
    });
    // ? assert(a.n == b.n);
    let s = a.n + b.n;
    a.n = v;
    b.n = v;  // ◀ W2
    ha.release_write(a);
    hb.release_write(b);
    s
}

} // verus!
