use vstd::prelude::*;
use vstd::atomic_ghost::*;
use vstd::cell::pcell::{PCell, PointsTo};
use vstd::modes::tracked_swap;
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVarAuth, GhostVar};
use vstd::resource::set::{GhostSetAuth, GhostSingleton};
use vstd::thread::{spawn, JoinHandle};
use std::sync::Arc;
verus! {
pub spec const MAXC: int = 1_000_000;
pub tracked struct Payload { pub perm: PointsTo<u64>, pub a: GhostVarAuth<int>, pub b: GhostVarAuth<int> }
pub open spec fn pay_ok(p: Payload, c: PCell<u64>, ida: Loc, idb: Loc) -> bool {
    &&& p.perm.id() == c.id() && p.a.id() == ida && p.b.id() == idb
    &&& 0 <= p.a@ <= MAXC && 0 <= p.b@ <= MAXC
    &&& *p.perm.value() == p.a@ + p.b@
}
struct_with_invariants! {
struct SpinLock { locked: AtomicBool<_, (Option<Payload>, Option<GhostSingleton<nat>>), _>, cell: PCell<u64>, ida: Ghost<Loc>, idb: Ghost<Loc>, uid: Ghost<Loc> }
spec fn wf(&self) -> bool {
    invariant on locked with (cell, ida, idb, uid) is (v: bool, g: (Option<Payload>, Option<GhostSingleton<nat>>)) {
        match g {
            (Some(p), None) => !v && pay_ok(p, cell, ida@, idb@),
            (None, Some(t)) => v && t.id() == uid@ && t@ < 2,
            _ => false,
        }
    }
}
}
impl SpinLock {
    spec fn ok(&self, p: Payload) -> bool { pay_ok(p, self.cell, self.ida@, self.idb@) }
    spec fn user(&self, t: GhostSingleton<nat>) -> bool { t.id() == self.uid@ && t@ < 2 }
    spec fn fid(&self, is_a: bool) -> Loc { if is_a { self.ida@ } else { self.idb@ } }
    fn new() -> (r: (SpinLock, Tracked<GhostSingleton<nat>>, Tracked<GhostSingleton<nat>>, Tracked<GhostVar<int>>, Tracked<GhostVar<int>>))
        ensures r.0.wf(), r.0.user(r.1@), r.0.user(r.2@), r.1@@ == 0, r.2@@ == 1,
            r.3@.id() == r.0.ida@, r.4@.id() == r.0.idb@, r.3@@ == 0, r.4@@ == 0,
    {
        let (cell, Tracked(perm)) = PCell::new(0u64);
        let tracked (a, fa) = GhostVarAuth::<int>::new(0);
        let tracked (b, fb) = GhostVarAuth::<int>::new(0);
        let tracked (mut au, sub) = GhostSetAuth::<nat>::new(Set::empty());
        let tracked t0 = au.insert(0nat);
        let tracked t1 = au.insert(1nat);
        let ghost (ia, ib, iu) = (a.id(), b.id(), au.id());
        let tracked p = Payload { perm, a, b };
        let locked = AtomicBool::new(Ghost((cell, Ghost(ia), Ghost(ib), Ghost(iu))), false, Tracked((Some(p), None)));
        (SpinLock { locked, cell, ida: Ghost(ia), idb: Ghost(ib), uid: Ghost(iu) }, Tracked(t0), Tracked(t1), Tracked(fa), Tracked(fb))
    }
    fn try_lock(&self, Tracked(me): Tracked<GhostSingleton<nat>>) -> (r: Result<Tracked<Payload>, Tracked<GhostSingleton<nat>>>)
        requires self.wf(), self.user(me),
        ensures r matches Ok(p) ==> self.ok(p@), r matches Err(t) ==> t@ == me,
    {
        let tracked mut mine: Option<GhostSingleton<nat>> = Some(me);
        let tracked mut out: Option<Payload> = None;
        let res = atomic_with_ghost!(&self.locked => compare_exchange(false, true); returning res; ghost g => {
            if res is Ok { tracked_swap(&mut g.0, &mut out); tracked_swap(&mut g.1, &mut mine); }
        });
        match res {
            Ok(_) => Ok(Tracked(out.tracked_unwrap())),
            Err(_) => Err(Tracked(mine.tracked_unwrap())),
        }
    }
    fn lock_solo(&self, Tracked(me): Tracked<GhostSingleton<nat>>, Tracked(other): Tracked<&GhostSingleton<nat>>) -> (p: Tracked<Payload>)
        requires self.wf(), self.user(me), self.user(*other), me@ != other@,
        ensures self.ok(p@),
    {
        let tracked mut mine: Option<GhostSingleton<nat>> = Some(me);
        let tracked mut out: Option<Payload> = None;
        let res = atomic_with_ghost!(&self.locked => compare_exchange(false, true); returning res; ghost g => {
            let tracked (gp, to) = g;
            let tracked mut to = to;
            if to is Some {
                let tracked mut t = to.tracked_unwrap();
                if t@ == me@ { t.disjoint(mine.tracked_borrow()); } else { t.disjoint(other); }
                to = Some(t);
            }
            assert(res is Ok);
            g = (gp, to);
            tracked_swap(&mut g.0, &mut out);
            tracked_swap(&mut g.1, &mut mine);
        });
        Tracked(out.tracked_unwrap())
    }
    fn unlock(&self, Tracked(p): Tracked<Payload>) -> (me: Tracked<GhostSingleton<nat>>)
        requires self.wf(), self.ok(p),
        ensures self.user(me@),
    {
        let tracked mut p = p;
        let tracked mut tok: Option<GhostSingleton<nat>> = None;
        atomic_with_ghost!(&self.locked => store(false); ghost g => {
            let tracked (mut gp, mut gt) = g;
            if gp is Some {
                p.perm.is_exclusive(&gp.tracked_borrow().perm);
            }
            tracked_swap(&mut gt, &mut tok);
            g = (Some(p), gt);
        });
        Tracked(tok.tracked_unwrap())
    }
    fn crit(&self, is_a: bool, Tracked(p): Tracked<&mut Payload>, Tracked(f): Tracked<&mut GhostVar<int>>)
        requires self.ok(*old(p)), old(f).id() == self.fid(is_a), old(f)@ < MAXC,
        ensures self.ok(*final(p)), final(f).id() == old(f).id(), final(f)@ == old(f)@ + 1,
    {
        let x = *self.cell.borrow(Tracked(&p.perm));
        self.cell.replace(Tracked(&mut p.perm), { proof { if is_a { p.a.agree(f); } else { p.b.agree(f); } } x + 1 });
        proof {
            let ghost v = f@;
            if is_a { p.a.update(f, v + 1); } else { p.b.update(f, v + 1); }
        }
    }
    fn locked_inc(&self, is_a: bool, Tracked(me): Tracked<GhostSingleton<nat>>, Tracked(f): Tracked<GhostVar<int>>, max_tries: u64)
        -> (r: (bool, Tracked<GhostSingleton<nat>>, Tracked<GhostVar<int>>))
        requires self.wf(), self.user(me), f.id() == self.fid(is_a), f@ < MAXC,
        ensures self.user(r.1@), r.2@.id() == f.id(), r.0 ==> r.2@@ == f@ + 1, !r.0 ==> r.2@@ == f@,
    {
        let tracked mut me = me;
        let tracked mut ff = f;
        let mut k: u64 = 0;
        while k < max_tries
            invariant self.wf(), self.user(me), ff == f, f.id() == self.fid(is_a), f@ < MAXC, k <= max_tries,
            decreases max_tries - k,
        {
            match self.try_lock(Tracked(me)) {
                Ok(p) => {
                    let Tracked(mut p) = p;
                    self.crit(is_a, Tracked(&mut p), Tracked(&mut ff));
                    let t = self.unlock(Tracked(p));
                    return (true, t, Tracked(ff));
                }
                Err(t) => { proof { me = t.get(); } }
            }
            k = k + 1;
        }
        (false, Tracked(me), Tracked(ff))
    }
}
fn solo_inc(l: &SpinLock, is_a: bool, Tracked(me): Tracked<GhostSingleton<nat>>, Tracked(other): Tracked<&GhostSingleton<nat>>, Tracked(f): Tracked<&mut GhostVar<int>>) -> (r: Tracked<GhostSingleton<nat>>)
    requires l.wf(), l.user(me), l.user(*other), me@ != other@, old(f).id() == l.fid(is_a), old(f)@ < MAXC,
    ensures l.user(r@), r@@ != other@, final(f).id() == old(f).id(), final(f)@ == old(f)@ + 1,
{
    let Tracked(mut p) = l.lock_solo(Tracked(me), Tracked(other));
    l.crit(is_a, Tracked(&mut p), Tracked(f));
    let Tracked(mut t) = l.unlock(Tracked(p));
    proof { t.disjoint(other); }
    Tracked(t)
}
fn solo_read(l: &SpinLock, Tracked(me): Tracked<GhostSingleton<nat>>, Tracked(other): Tracked<&GhostSingleton<nat>>, Tracked(fa): Tracked<&GhostVar<int>>, Tracked(fb): Tracked<&GhostVar<int>>) -> (r: u64)
    requires l.wf(), l.user(me), l.user(*other), me@ != other@, fa.id() == l.ida@, fb.id() == l.idb@,
    ensures r == fa@ + fb@,
{
    let Tracked(p) = l.lock_solo(Tracked(me), Tracked(other));
    let x = *l.cell.borrow(Tracked(&p.perm));
    proof { p.a.agree(fa); p.b.agree(fb); }
    let _ = l.unlock(Tracked(p));
    x
}
fn worker(l: &SpinLock, is_a: bool, Tracked(me): Tracked<GhostSingleton<nat>>, Tracked(f): Tracked<GhostVar<int>>, n: u64)
    -> (r: (u64, Tracked<GhostSingleton<nat>>, Tracked<GhostVar<int>>))
    requires l.wf(), l.user(me), f.id() == l.fid(is_a), 0 <= f@, f@ + n <= MAXC,
    ensures l.user(r.1@), r.2@.id() == f.id(), r.2@@ == f@ + r.0, r.0 <= n,
{
    let mut t = Tracked(me);
    let mut g = Tracked(f);
    let mut s: u64 = 0;
    let mut i: u64 = 0;
    while i < n
        invariant l.wf(), l.user(t@), g@.id() == f.id(), f.id() == l.fid(is_a), g@@ == f@ + s, s <= i <= n, f@ + n <= MAXC,
        decreases n - i,
    {
        let (ok, t2, g2) = l.locked_inc(is_a, t, g, 100);
        t = t2;
        g = g2;
        if ok { s = s + 1; }
        i = i + 1;
    }
    (s, t, g)
}
fn driver() -> (r: Option<(u64, u64, u64)>)
    ensures r matches Some((total, sa, sb)) ==> total == 1 + sa + sb,
{
    let (l, Tracked(t0), Tracked(t1), Tracked(fa), Tracked(fb)) = SpinLock::new();
    let tracked mut fa = fa;
    let Tracked(t0) = solo_inc(&l, true, Tracked(t0), Tracked(&t1), Tracked(&mut fa));
    let l = Arc::new(l);
    let l2 = l.clone();
    let ghost uid = l.uid@;
    let ghost idb = l.idb@;
    let h = spawn(move || -> (o: (u64, Tracked<GhostSingleton<nat>>, Tracked<GhostVar<int>>))
        ensures o.1@.id() == uid, o.1@@ < 2, o.2@.id() == idb, o.2@@ == o.0
        { worker(&*l2, false, Tracked(t1), Tracked(fb), 50) });
    let (sa, Tracked(t0), Tracked(fa)) = worker(&*l, true, Tracked(t0), Tracked(fa), 50);
    match h.join() {
        Ok(o) => {
            let (sb, Tracked(t1), Tracked(fb)) = o;
            let tracked mut t0 = t0;
            proof { t0.disjoint(&t1); }
            let total = solo_read(&*l, Tracked(t0), Tracked(&t1), Tracked(&fa), Tracked(&fb));
            Some((total, sa, sb))
        }
        Err(_) => { assert(false); None }
    }
}
}
